# PCP for PPAD — roadmap to a complete Lean proof

> [!IMPORTANT]
> **Write a third PDF, the Final Version. Leave both existing papers unchanged.**
> The [original preprint](paper/original/paper.pdf) and the [readable revision](paper/PCP-for-PPAD-readable.pdf) are read-only references, including their source trees `paper/original/` and `paper/latex/`. Preserve the copies currently on disk, including uncommitted changes.
>
> The [**Final Version**](paper/PCP-for-PPAD-final.pdf) is the natural-language account of the Lean development. Draw inspiration from both papers, but let the actual Lean definitions, proofs and algorithms determine what it says. Write it incrementally in `paper/final/main.tex` and its own section files. Build only to `paper/PCP-for-PPAD-final.pdf`. Never overwrite either reference PDF.

**Goal.** Prove [Theorem 2.7](paper/PCP-for-PPAD-readable.pdf#page=9) end to end in Lean, including the actual deterministic algorithms and their runtime. Then finish the applications and extensions. Change the proof wherever necessary, preserve the mathematical conclusion and explain each change in the Final Version.

**Current position.** Phases 0–5 are complete at their stated interfaces. The [public constructor](PcpForPpadFormalizationAndCleanup/Outer/Codes/Constructor.lean) and [packed guarantees](PcpForPpadFormalizationAndCleanup/Outer/Codes/Interface.lean) supply the outer codes under the four explicit Phase 5 citations. The [encoded paths and field](paper/PCP-for-PPAD-final.pdf#page=19) work for every regular graph with separated binary encodings. The [estimator](paper/PCP-for-PPAD-final.pdf#page=23) assumes the stated local access and sampling guarantees. [Replica expansion](paper/PCP-for-PPAD-final.pdf#page=17) uses the explicit MGG hypothesis. The [walk sampler](paper/PCP-for-PPAD-final.pdf#page=18) gives confidence averaged over starting sites for any walk with the stated contraction. [The transcript graph](PcpForPpadFormalizationAndCleanup/Macrograph/Interface.lean) proves revised Lemma 7.6 for promised inputs of positive width. Its source, actual successor, local rules, validity test, decoder and size bounds are verified in Lean. The polynomial bounds refer to the annotated programs. [Conditional assembly](PcpForPpadFormalizationAndCleanup/Assembly/Conditional.lean) still requires the other construction laws and `BrouwerCube`. See [the complete macrograph proof](paper/PCP-for-PPAD-final.pdf#page=15) and the [proof ledger](paper/final/proof-ledger.json).

**Next increment.** Begin 6.1 with certified full-slot operations on the output of `Outer.construct`. Use `Public.Valid.codes` to specialize the checks to any slot tuple. The restricted solves and common-axis tests are available for the program proofs. The machine work in 11.6 can proceed independently from the verified delimiter test.

| Milestone | Evidence required | Status |
|---|---|---|
| M1 · Proof structure | Typed interfaces, a conditional assembly proof and an owner for every obligation | Complete |
| M2 · Main theorem relative to citations | A concrete reduction and decoder with all four clauses, assuming at most `CitedTheorems` | Open |
| M3 · Verified runtime | Polynomial-time machines on encoded inputs that compute those same algorithms | Open |
| M4 · Unconditional main theorem | M2 and M3 with every external mathematical assumption discharged | Open |
| M5 · Complete paper | M4 plus all applications, extensions, dependencies and the synchronized Final Version | Open |

All section and theorem numbers below refer to the two reference papers. The [statement map](#statement-map) links them to the work items. Follow the [Final Version workflow](#final-version-workflow) for every increment, including any departure from either paper.

## Starting point before Phase 0

Baseline on 2026-12-13, including the working tree on `paper-top-down`. Lean, Mathlib and cslib are pinned to v4.36.0. The build and paper index check pass. The [generated status table](paper/latex/lean-status-table.tex) classifies the 43 revised entries as 8 proved, 5 definitions, 10 partial or conditional, and 20 unformalized. The index's 23 linked entries include definitions and conditional results. These counts do not measure proof completion. On 2026-12-16 Lean, Mathlib and cslib moved to v4.37.0 (pins in [CLAUDE.md](CLAUDE.md)). Two proofs lost tactic lines that `simp` now makes redundant, and six uses of three deprecated lemmas were renamed. No statement changed.

| Existing work | What remains |
|---|---|
| [Problems](PcpForPpadFormalizationAndCleanup/Problems.lean) and [Main](PcpForPpadFormalizationAndCleanup/Main.lean) | Build the specific `Reduction` for which `MainStatement` holds. Prove the complete encoding bound. |
| [Cost](PcpForPpadFormalizationAndCleanup/Cost.lean) | `TimeM` adds declared costs. Prove that the encoded computations actually run in polynomial time. |
| [Totality](PcpForPpadFormalizationAndCleanup/Totality.lean) | Supply `BrouwerCube` to `exists_acceptable`, or prove the required totality by another verified route. |
| [Macrograph](PcpForPpadFormalizationAndCleanup/Macrograph.lean) | Connect the abstract prefix and endpoint lemmas to both circuits and the full cyclic schedule. |
| [Remainder](PcpForPpadFormalizationAndCleanup/Remainder.lean) and [Finite differences](PcpForPpadFormalizationAndCleanup/FiniteDifference.lean) | Lift polynomial identities to the actual coded programs, including their auxiliary certificates. |
| [Soundness](PcpForPpadFormalizationAndCleanup/Soundness/Pipeline.lean) | Derive the hypotheses of `decoding_of_cone_bounds` from the constructed circuit. Recover an End-of-Line solution from its rounded word. |

## Final theorem and proof boundaries

Keep the existing `PcpForPpad` namespace, `Reduction` and `MainStatement`. The following are **target signatures**. Introduce `FixedParams`, `paperReduction` and `MachineVerified` incrementally.

```lean
-- M2
theorem pcp_for_ppad_of_cited (h : CitedTheorems) :
    ∃ c : FixedParams, MainStatement (paperReduction c)

-- M4
theorem pcp_for_ppad :
    ∃ c : FixedParams,
      MainStatement (paperReduction c) ∧ MachineVerified (paperReduction c)
```

`FixedParams` contains only fixed numerical choices and finite construction data. Keep arbitrary algorithms, correctness hypotheses, oracles and advice indexed by input length out of it. Implement `paperReduction` explicitly. At M3, prove the second signature with the remaining citation assumptions and **the same witness** for correctness and machine execution.

The four obligations stay fixed across all revisions.

1. **Totality.** For every generalized circuit of complete length `M`, an acceptable rational assignment exists with encoding length at most one fixed polynomial `p(M)`.
2. **Size.** For every instance of length `N`, the complete output has length at most `A · N · ⌈log₂(N + 2)⌉ᵇ`.
3. **Construction.** One uniform deterministic algorithm builds that output in time polynomial in `N`.
4. **Robust decoding.** For every promised positive-width instance and every acceptable assignment, the decoder returns a nonzero solution in time polynomial in `N` plus the assignment length. The adversary may concentrate all allowed failures anywhere.

Use fixed rational `0 < ε < 1/10` and `0 < δ < 1`. Preserve the exact gate predicates, all size quantifiers and deterministic uniformity. Keep the stronger real-assignment soundness lemma separate from the finite rational decoder.

## How to work through the phases

The ranges below preserve the original planning milestones. They indicate sequence only. For example, eliminating a single citation in Phase 12 could take more work than several earlier phases combined. Track progress by discharged obligations and successful checks.

- Use the existing library root to import new modules. Grow the directories listed below as work begins. Retain compatible imports for existing proofs.
- Start the macrograph after the encoding work in Phase 1. Spectral theory, geometry, inner algebra, machine semantics and individual external proofs can then progress independently as their prerequisites become available.
- The outer route is **2 + 3 → 5 → 6**. The inner route is **7 + 3 → 8**, then **8 + 4 → 9**. Both routes meet at **10 → 11**. Totality can proceed independently. Phase 13 can begin once its prerequisites are proved.
- Share geometry, sampling, circuit construction and soundness between the two scales. Prove the inner gadget without assuming the outer circuit that will later invoke it.

### Phase 0 · Specification and integration fixes · 0–3

**Read** [§2](paper/latex/sec-prelim.tex), [§14](paper/latex/sec-lean.tex) and [Appendix A](paper/latex/sec-encoding.tex).

- [x] **0.0** Create the independent Final Version source tree, build and Lean index. Start with a natural-language account of the checked definitions, existing proofs and their open hypotheses. Add the source correspondence table and make the new workflow the one documented for future contributors.
- [x] **0.1** Add a version of the proximity and decoding chain requiring displacement only at replica means in the cube. Prove means remain in the cube and repeated vectors preserve the base norm. Keep the existing stronger-hypothesis theorems as wrappers.
- [x] **0.2** Prove a logarithmic length bound for `binDigits` and `selfDelim`, including zero. Derive wire, gate and rational encoding bounds. Preserve the linear estimate used by totality.
- [x] **0.3** Extend `budgets_satisfiable` to rational parameters meeting all strict bounds, including the gadget tolerance, physical margin, overload, synchronization and residual inequalities. Preserve one actual Boolean tolerance.
- [x] **0.4** Define `MacrographSpec`, `OuterRepresentationSpec`, `PortSpec`, `GeometrySpec`, `AccessSpec` and `RobustCircuitSpec`. Separate algorithm data from laws. Specify finite sizes, uniform constants, correctness domains and computational costs.
- [x] **0.5** Prove conditional assembly from these interfaces and totality. Record which later task provides each hypothesis. Start the declaration-level ledger from the statement map below, including unnumbered assembly and runtime obligations.

**Exit M1.** Each premise of conditional assembly has a precise Lean type, a paper reference and a task that will prove it. No interface assumes the main conclusion.

#### M1 evidence and remaining providers

```lean
theorem main_of_interfaces (D : AssemblyData) (h : AssemblyLaws D) (hB : BrouwerCube) :
    MainStatement D.toReduction
```

[Data](PcpForPpadFormalizationAndCleanup/Interfaces/Data.lean) fixes the programs and a common finite layout. [Contracts](PcpForPpadFormalizationAndCleanup/Interfaces/Contracts.lean) quantifies the remaining laws. The six contracts describe what assembly consumes. Phase 2 now supplies the full macrograph guarantees. The remaining interfaces still require their constructions. The ledger assigns the individual fields to tasks in `providers`.

| Premise | What supplies it | Where it enters |
|---|---|---|
| `MacrographSpec` | [`macrograph_of_build`](PcpForPpadFormalizationAndCleanup/Macrograph/Interface.lean) installs the concrete graph and extractor given their layout and cost budget | The projected endpoint gives a nonzero solution |
| `OuterRepresentationSpec` | 5–6 prove exact raw recovery and endpoint projection | The recovered word identifies a valid macrograph endpoint |
| `PortSpec` | 8.5 and 9.5 give global symbol recovery and block cost | [Block counting](PcpForPpadFormalizationAndCleanup/Foundations/Hamming.lean) converts bit errors to symbol errors |
| `GeometrySpec` | 4.4 and 10.1 give displacement and the binary first block | [Mean restriction](PcpForPpadFormalizationAndCleanup/Soundness/BaseSpace.lean) and [rounding](PcpForPpadFormalizationAndCleanup/Soundness/Displacement.lean) |
| `AccessSpec` | 4.5–4.6 and 10.2 give strict empirical estimator accuracy | Fine residual |
| `RobustCircuitSpec` | [Replica mixing](PcpForPpadFormalizationAndCleanup/Expanders/Replica.lean) assumes MGG. Tasks 10.3–10.6 must supply the physical cone estimates | Real recovery before rational decoding |
| `ResourceLaws` and stage costs | 11.2–11.4 count gates, parameters and annotated work on all typed inputs | [Complete bit length](PcpForPpadFormalizationAndCleanup/Foundations/EncodingBounds.lean) and the two polynomial bounds |
| Numerical choices | 11.1 supplies the upstream data and radius gap, then [rational feasibility](PcpForPpadFormalizationAndCleanup/Soundness/RationalBudgets.lean) supplies the last choices | One gate tolerance and failure fraction across all clauses |
| `BrouwerCube` | 12.1, used explicitly until proved | [Totality](PcpForPpadFormalizationAndCleanup/Totality.lean) for arbitrary circuits |

### Phase 1 · Shared foundations · 3–9

**Modules** `Foundations/` and `Complexity/`. Build only the infrastructure required by the next consuming proof.

- [x] **1.1** Prove circuit size and output counts are bounded by `I.N`. Implement deterministic bit encodings and parsers, with round trips on valid inputs and total defaults. Restrict `encodeRat` round trips to its nonnegative domain.
- [x] **1.2** Extend `relDist` and `recover_blocks` from Phase 0 with metric laws, joint error support and the remaining concatenation results.
- [x] **1.3** Implement finite rational distributions, expectation, variance, Markov bounds, concentration, total variation and bounded answer trees. Track the unconditional distribution of each hypothetical query, including unused branches.
- [x] **1.4** Prove explicit polynomial and polylogarithmic bounds under composition. Track constants separately from input-dependent values.
- [x] **1.5** Build generalized circuits with fresh nodes, unique output ownership, disjoint gate sets, reusable wiring and exact gate counts. Allow cycles through preallocated replica nodes.
- [x] **1.6** Define charged bit operations, bounded loops, finite enumerations, arithmetic and linear systems. Start a verified simulation of these operations on cslib machines. Prove cost, output size and semantics together.

**Evidence.** [Parsing](PcpForPpadFormalizationAndCleanup/Foundations/Encoding.lean) includes a canonical whole-input check and suffix-preserving readers. [Charged primitives](PcpForPpadFormalizationAndCleanup/Complexity/Primitives.lean) include rational width bounds and rectangular elimination with an explicit field-operation charge. [The delimiter machine](PcpForPpadFormalizationAndCleanup/Complexity/Machine.lean) tests the two symbols at the head in three steps and composes with verified continuations. See [the finite algorithms](paper/PCP-for-PPAD-final.pdf#page=11).

**Machine obligations for 11.6.** Extend the delimiter instruction to whole-record parsing, serialization, and rejection of malformed inputs. Simulate bit gates, integer and rational arithmetic, loops, search, enumeration, and elimination with bounds for the chosen field representation. Establish machine agreement and overhead for the graph construction, validity test, extractor and final assembled algorithms. The current charge proofs use `TimeM` and do not discharge M3.

### Phase 2 · Transcript macrograph · 9–16

**Read** [original §2](paper/original/latex/sections/02-macrograph.tex) and [revised §7](paper/latex/sec-macrograph.tex). **Build** `Macrograph/` after 1.1.

- [x] **2.1** Normalize fan-out by copy trees and add a separate terminal copy for each listed output. Use cslib's `Program.trace` to prove evaluation is preserved. Bound the total number of positions by a constant times `N`.
- [x] **2.2** Pad to a power of two `h`. Define both position permutations, content and occupation arrays, full transcripts and forward and reconstruction templates.
- [x] **2.3** Instantiate `ValidPrefix`, `exists_validPrefix_iff` and `first_obstruction`. Prove `kf(y) = h ↔ P(S(y)) = y` and `kr(y) = h ↔ S(P(y)) = y`.
- [x] **2.4** Formalize the four phases. Prove boundary agreement at `h`, `2h`, `3h` and the wrap from `4h` to zero.
- [x] **2.5** Define total forward and reverse proposals. Prove reciprocity, local existence flags, in/out-degree at most one, no self-edges and no isolated vertices.
- [x] **2.6** Compute the unique exceptional source at stage `2h − kr(0)` and its actual successor. Use the existing endpoint lemmas to decode every other endpoint.
- [x] **2.7** Prove bounded operand multiplicity, sparse additive edits, public frame tables, linear label size and polynomial construction and decoding time.

**Evidence.** [`full_macrograph`](PcpForPpadFormalizationAndCleanup/Macrograph/Interface.lean) has only the width and promise hypotheses. [Copy trees](PcpForPpadFormalizationAndCleanup/Macrograph/Normalization.lean) route each operand through its previous occurrence. [The two orders](PcpForPpadFormalizationAndCleanup/Macrograph/Transcript.lean) swap equal padded blocks, so a single completion proof handles both directions. [The schedule](PcpForPpadFormalizationAndCleanup/Macrograph/Schedule.lean) uses one cancellation proof, [the labels](PcpForPpadFormalizationAndCleanup/Macrograph/Labels.lean) implement the finite graph, and [the public records](PcpForPpadFormalizationAndCleanup/Macrograph/Local.lean) implement the edits and tests. The algorithms never enumerate the graph.

The [two-bit regression](tests/Phases12.lean) reads the serialized public records and follows all 485 steps from the source to the sink, which decodes to `11`.

**Size review.** Cumulative library counts include generated doc links and exclude the import root and tests. The declaration count follows the ledger scanner. It counts definitions and proofs separately from structure fields.

| Checkpoint | Lean lines | Declarations |
|---|---:|---:|
| Shared foundations | 4,783 | 332 |
| Copy trees | 5,064 | 366 |
| Both transcript orders | 5,311 | 407 |
| Schedule and endpoints | 5,767 | 458 |
| Finite labels | 5,986 | 485 |
| Public records and edits | 6,393 | 536 |
| Principal theorem and assembly adapter | 6,582 | 551 |
| Final review including local validity, rational widths and exact-length parsing | 6,795 | 568 |

At the end of Phase 2 the library had 137 theorems and 127 lemmas. Separate label and record modules keep serialization and the finite local rules out of the endpoint argument. The former polynomial monotonicity proof now uses cslib directly.

### Phase 3 · Spectral theory and replica expansion · 16–22

**Read** [revised §5](paper/latex/sec-robust.tex) and original §§3, 6, 8 and 9. **Build** `Expanders/` using 1.3.

- [x] **3.1** Define labelled averaging operators, stationary measures, inverse pairs, orthogonal projections and contraction on mean-zero vectors.
- [x] **3.2** Prove mixing, half-lazy and powered walk bounds, product expansion and exceptional-neighborhood counting.
- [x] **3.3** Build the actual 16-label replica operator from `mggMove` and eight identities. Derive invariance, range preservation and contraction with `κ = 1/100` from `MGGNumericalRadius` for every positive modulus. Retain loops and repeated labels.
- [x] **3.4** Prove averaged expander-walk sampling with the required variance, support size and marginal bounds.

**Exit.** The concrete operator supplies the spectral premises of `coarse_sync_lt` and the decoding chain. Only the MGG bound remains external for that operator.

**Evidence.** [Labelled averaging](PcpForPpadFormalizationAndCleanup/Expanders/Averaging.lean) preserves uniform measure and coordinate intervals. The [spectral proofs](PcpForPpadFormalizationAndCleanup/Expanders/Spectral.lean) cover half-lazy steps, powers and products. One [variance estimate](PcpForPpadFormalizationAndCleanup/Expanders/Mixing.lean) gives outer halving and inner contraction by a factor of sixteen. The [outer decoder](PcpForPpadFormalizationAndCleanup/Outer/Codes/Correction.lean) proves containment in 5.5. The inner case belongs to 8.3.

[`replica_mixing` and `layout_mixing`](PcpForPpadFormalizationAndCleanup/Expanders/Replica.lean) give the gap on the two-dimensional modular array and on a square finite layout. The [regressions](tests/Phase3.lean) instantiate `coarse_sync_lt` with that operator. The only external input is `MGGNumericalRadius`, due in 12.2.

[Walk sampling](PcpForPpadFormalizationAndCleanup/Expanders/Sampling.lean) chooses the batch size before the graph and tests all candidate statistics before adaptive selection. Each observation uses a fresh auxiliary seed. The proof averages over starts and bounds the support separately at each fixed start. The estimator uses these statistical guarantees through its access contract. Tape rounding and routing remain in 10.2–10.3.

**Size review.** Counts follow the same convention as Phase 2.

| Checkpoint | Lean lines | Declarations |
|---|---:|---:|
| Labelled averages | 6,960 | 589 |
| Spectral transformations and products | 7,240 | 611 |
| Mixing, counting and probability | 7,531 | 646 |
| Replica operator and layout | 7,719 | 665 |
| Sampling | 8,013 | 688 |
| Final review with the projection identity and symmetry of powers | 8,034 | 692 |

At the end of Phase 3 the library has 183 theorems and 174 lemmas. The two factor bounds use one row contraction proof after swapping coordinates. The sampling and mixing arguments share one centered product identity. Rational and real versions of Chebyshev use the same proof with rational masses.

### Phase 4 · Encoded-path geometry · 22–34

**Read** [original §10](paper/original/latex/sections/10-geometry.tex) and [revised §4](paper/latex/sec-geometry.tex). **Build** `Geometry/` using 0.1 and 1.2–1.3.

- [x] **4.1** Construct the four-block cube, normalized norm, separated binary vertex encodings, edge polygons and special vertical at the public source.
- [x] **4.2** Prove the binary chord inequality, separation of nonconsecutive segments, fillet geometry, local chain bounds, uniqueness and stability of nearest-point projection away from endpoints.
- [x] **4.3** Prove radial displacement first on a straight segment, then on rounded junctions. Treat the vertical, agreement at fourth-block mean `1/2`, the upper face and coordinatewise clipping separately.
- [x] **4.4** Prove boundedness, continuity away from endpoints and displacement at least `c* · β` whenever every desired endpoint is farther than `10τ`, for all allowed step sizes. Make constants uniform in graph and word length.
- [x] **4.5** Formalize validation with a fixed reference per seed, incident flags, average bit accuracy, statistics and the additional physical-read condition. Distinguish logical calls from physical queries.
- [x] **4.6** Prove two-seed coverage, preallocate the finite candidate list, prove uniform component stability and implement the bounded dyadic estimator. Prove its average squared error before conditioning on any selected branch.

**Exit.** [Theorem 4.1](PcpForPpadFormalizationAndCleanup/Geometry/Field.lean) and [Lemma 4.3](PcpForPpadFormalizationAndCleanup/Geometry/Procedures.lean) are generic in the graph and bit layout. Each scale supplies its own regular graph, separated binary code and local access implementation. The physical-read clause is required only for the expanded physical count.

**Evidence.** [The path construction](PcpForPpadFormalizationAndCleanup/Geometry/Curve.lean) trims a fixed fraction of each leg and uses quadratic arcs. This eliminates the need to estimate leg lengths. [One local chart](PcpForPpadFormalizationAndCleanup/Geometry/Chord.lean) controls both the projection and every scalar component. The field returns toward the public top outside the tube. For 32a < d and 512τ ≤ ad² it gives [clipped displacement](PcpForPpadFormalizationAndCleanup/Geometry/Displacement.lean) at least τβ/2 for every 0 < β ≤ τ away from the desired endpoints. [The Final Version](paper/PCP-for-PPAD-final.pdf#page=21) explains the changes to the references.

[The schedule](PcpForPpadFormalizationAndCleanup/Geometry/Schedule.lean) uses seven word roles and ten pieces. The first seed covers the start of an edge and the ordinary junction, the second covers the rest, and the two public pieces stay enabled. [One-bit evaluation](PcpForPpadFormalizationAndCleanup/Geometry/Readout.lean) reuses the full drawing formulas. [Average accuracy](PcpForPpadFormalizationAndCleanup/Geometry/Accuracy.lean) charges fixed calls before selection, with statistical tolerances independent of the sample count. [The adapters](PcpForPpadFormalizationAndCleanup/Geometry/Interface.lean) give the geometry law, the rounded-word decoder and the estimator law for a certified finite replica list. The local implementations, construction of that list and physical substitution are later obligations. The finite lookup is a mathematical table. Its machine implementation and cost remain in Phase 11.

**Size review.** Phase 4 adds 3,487 library lines and 323 declarations, including 45 theorems and 163 lemmas. The cumulative totals are 11,521 lines and 1,015 declarations. [Regressions](tests/Phase4.lean) cover a one-edge graph, a two-cycle, fillet joins, the upper face, threshold ties, rejected seeds and invalid tables.

### Phase 5 · Outer group and twisted square codes · 34–45

**Read** [original §3](paper/original/latex/sections/03-outer-codes.tex) and [revised §8](paper/latex/sec-outer.tex). **Build** `Outer/Codes/` using 2–3.

- [x] **5.1** Construct the three prime blocks, projective actions and semidirect product `Γ`. Prove quasilinear group order and polylogarithmic Fourier orbit sizes for every input size.
- [x] **5.2** Prove translation seed existence, deterministic search bounds and uniform expansion, including the passage from the elementary subgroup to the projective product.
- [x] **5.3** Construct the outer field, roots of unity and scalar checking matrices. Prove local distance and tensor agreement for joint vector supports.
- [x] **5.4** Construct commuting twists and simultaneous systematic extensions. Prove full-code proximity, one-axis distance, exact comparisons and near-code estimates.
- [x] **5.5** Build the local corrector. Use the spectral estimate from 3.2 and prove that the local decoder confines all errors to the neighborhoods determined by corrupted positions.

**Exit.** Prove Theorem 8.3 and Lemma 8.4 with deterministic constructions. Initially isolate Goldbach, Linnik, Bourgain–Gamburd and MGG in the relevant lemmas.

**Evidence.** [The Final Version](paper/PCP-for-PPAD-final.pdf#page=24) covers the projective action, the finite window count replacing entropy and the two approximate projections. [Uniform choices](PcpForPpadFormalizationAndCleanup/Outer/Codes/Uniform.lean) fix the base degree before the agreement constant and Cayley degree. [Simultaneous search](PcpForPpadFormalizationAndCleanup/Outer/Codes/Choice.lean) uses selector specializations, then tests all required minors and the 26 parity systems. [The packed encoder](PcpForPpadFormalizationAndCleanup/Outer/Codes/Packed.lean) has perfect completeness and joint proximity. [Restricted parity](PcpForPpadFormalizationAndCleanup/Outer/Codes/Restricted.lean) exposes the solve on one frequency block. [Correction](PcpForPpadFormalizationAndCleanup/Outer/Codes/Recovery.lean) works on all packed rows and repeated control with independently completed cones.

**Construction and costs.** [The constructor](PcpForPpadFormalizationAndCleanup/Outer/Codes/Constructor.lean) accepts a circuit and three binary frequencies. It searches for the block primes, field and root, builds [both generator lists](PcpForPpadFormalizationAndCleanup/Outer/Codes/Generators.lean) and uses [product orders and coordinate bases](PcpForPpadFormalizationAndCleanup/Outer/Codes/Orders.lean) to test the checking matrices. [The cost polynomial and public storage bound](PcpForPpadFormalizationAndCleanup/Outer/Codes/Polynomial.lean) are detailed on [page 30](paper/PCP-for-PPAD-final.pdf#page=30). The [synchronous program](PcpForPpadFormalizationAndCleanup/Outer/Codes/Budgets.lean) charges all local decoding passes. Phase 11 connects these annotations to machine steps. Phase 12 discharges the four mathematical hypotheses.

**Size review.** Phase 5 adds 7,293 library lines and 586 declarations across 60 modules, including 177 theorems and 85 lemmas. The cumulative totals are 18,814 lines and 1,601 declarations. One direction proof handles both axes by transposition. The [regressions](tests/Phase5.lean) include repeated primes and labels, singular checks, mixed slots, malformed padding, rejection and strict decoding boundaries.

### Phase 6 · Certified programs and local evolution · 45–56

**Read** [original §4](paper/original/latex/sections/04-outer-programs.tex), [original §5](paper/original/latex/sections/05-outer-representation.tex) and [revised §9](paper/latex/sec-evolve.tex). **Build** `Outer/Programs/` and `Outer/Representation/` after 5.

- [ ] **6.1** Implement certified full-slot operations, fixed query neighborhoods, Walsh and Fourier transforms, shifts and interpolation.
- [ ] **6.2** Prove simultaneous scratch restoration and reversible orbit-by-orbit filling with the public clock.
- [ ] **6.3** Encode the macrograph's bounded-incidence row systems. Use the existing remainder and root-counting theorems to prove a constant gap for false equations.
- [ ] **6.4** Extend finite-difference closure to the entire persistent certificate tuple. Prove the degree drop, preparation schedule and local forward and reverse updates.
- [ ] **6.5** Prove packed tester completeness, proximity and distance. Implement correction, exact recovery after logarithmically many global rounds and endpoint extraction.
- [ ] **6.6** Prove `|Γ| = O(N polylog N)`, `L = (⌈log₂(N+2)⌉ + Cbase)^CL` and one local Boolean exponent valid for every fixed number of correction rounds.

**Exit.** Instantiate `OuterRepresentationSpec` and prove Theorem 9.4, including every algorithm, its uniform bounds and public source data.

### Phase 7 · Inner algebra · 56–64

**Read** [original §7](paper/original/latex/sections/07-inner-algebra.tex) and [revised §10](paper/latex/sec-inner.tex). **Build** `Inner/Algebra/` using Phase 1. Develop this independently of the outer code.

- [ ] **7.1** Build the finite-field tower, clock, read-only ports, work tape, sparse edits and progress states. Prove one path per input tuple and identify its output endpoint.
- [ ] **7.2** Prove cyclic interpolation including descent at zero, canonical linear certificates, smooth verification and clock-indexed formulas.
- [ ] **7.3** Establish derivative closure, dependency tags, literal one-port ancestry, common dimension and inheritance of full labels.
- [ ] **7.4** Build projection stacks and bounded radix probes. Prove exact validity, affine neighbor updates, source correspondence and the Boolean degree bound.
- [ ] **7.5** Prove the inner algebra interface and uniform polynomial bounds over the padded template. Keep the port layout independent of the later choice of arity.

**Exit.** Supply the exact algebraic input to original §8, including verification auxiliaries and all deterministic indexing algorithms.

### Phase 8 · Inner binary encoding and correction · 64–73

**Read** [original §8](paper/original/latex/sections/08-inner-binary.tex) and revised §10. **Build** `Inner/Binary/` after 3 and 7.

- [ ] **8.1** Construct the affine expanding group and systematic row extension. Derive expansion from the finite versions of Kazhdan's and Shalom's bounds.
- [ ] **8.2** Define balanced point, line and product blocks with smooth probes. Prove vector and deleted-domain low-degree replacement from scalar Friedl–Sudan, then addition, homogeneity and axis replacement.
- [ ] **8.3** Prove smooth testing and distance. Establish one-axis and two-axis support contraction and consistency of repeated addresses within each cone.
- [ ] **8.4** Prove inner-table prediction, consistent bit simulation, average correction from one fixed radius and query density on every hypothetical branch. Recover incident flags and encoded neighbors.
- [ ] **8.5** Implement deterministic global port recovery by table and fiber plurality, line reconstruction and majority over directions. Prove success in the specified radius and polynomial runtime.

**Exit.** Prove Lemma 10.3 and the full original binary interface. The recovery radius is fixed before the requested accuracy and query density.

### Phase 9 · Standardized port and decision gadget · 73–80

**Read** [original §9](paper/original/latex/sections/09-inner-gadget.tex), original §6's port theorem and revised §10. **Build** `Inner/Gadget/` after 4 and 8.

- [ ] **9.1** Construct the dummy port and its tester and decoder. Prove its distance, degree bound, recovery radius and independence from later arity, size factor and output loss.
- [ ] **9.2** Prove virtual access to the true source and first successor using the original port indices. Validate candidates for the fixed external tuple.
- [ ] **9.3** Enumerate rational tapes with total variation controlled at the scale `max(4m_in, S₀)`. Prove internal and external read loads separately. Route each occurrence and build all subcircuit gates.
- [ ] **9.4** Apply geometry, synchronization, charging and endpoint proximity inside the gadget. Prove the designated-output loss bound even when failures concentrate on extraction gates.
- [ ] **9.5** Prove the full `PortSpec`, including gate count, occurrences per external position, threshold bit costs and polynomial construction time.

**Exit.** Prove Theorem 10.1 for every permitted Boolean function. The outer caller may route each comparison separately and need only trust the proved output-loss guarantee.

### Phase 10 · Outer composition and soundness · 80–88

**Read** [original §6](paper/original/latex/sections/06-outer-composition.tex), [revised §5](paper/latex/sec-robust.tex), [§6](paper/latex/sec-soundness.tex) and [§12](paper/latex/sec-assembly.tex). **Build** `Composition/` and extend `Soundness/` after 4, 6 and 9.

- [ ] **10.1** Concatenate port encodings of raw symbols. Prove separation and global decoding within `ρdec = rB · ρraw / 2`. Implement flags, substitution, binary validation and average correction of each required word role.
- [ ] **10.2** Instantiate the geometric estimator using expander samples. Enumerate deterministic square tape lists with total variation at most `η₀ / S₀`. Reserve accuracy slack so the empirical error norm is strictly below `c* · κ / 100`.
- [ ] **10.3** Allocate square cohorts, route physical reads and designated outputs round robin, and construct disjoint direct cones and shared invocations. Count all branches including defaults and unused answers.
- [ ] **10.4** Prove the coarse direct-cone inequality for arbitrary decision values. Derive synchronization before using decision correctness.
- [ ] **10.5** Derive all five deterministic charges from the layout. Prove the ratio bound `|T| ≤ Ctot · #cones`, overload, excessive deviations, empirical threshold ambiguity and spoiled-read bounds.
- [ ] **10.6** Induct along the ideal answer sequence. Prove inactive multiplexer branches cannot corrupt a selected answer. Establish the fine direct-cone inequality and the pointwise residual bound for stable, unstable and failed outputs.
- [ ] **10.7** Apply the decoding chain to the actual circuit and arbitrary real assignments meeting the gate budget. Show that the rounded first block lies within the global recovery radius.

| Premise currently supplied to the analytic proof | Provider |
|---|---|
| Range, invariance and replica contraction | 3.3 |
| Field on repeated vectors and displacement for their means | 0.1, 4.3–4.4 |
| Endpoint set and its binary first block | 4.1, 6.5, 10.1 |
| Estimator accuracy on fixed tapes | 3.4, 4.6, 10.2 |
| Failed and unstable densities | 9.4, 10.3–10.5 |
| Pointwise residual | 10.4–10.6 |
| Numerical budgets | 0.3, 11.1 |

**Exit.** Instantiate `RobustCircuitSpec`. No premise about cone behavior, estimator accuracy, spectral contraction or failure sets is left to the caller of the concrete decoding theorem.

### Phase 11 · Main theorem and computational complexity · 88–93

**Read** [totality](paper/latex/sec-totality.tex), [assembly](paper/latex/sec-assembly.tex) and [the target statement](PcpForPpadFormalizationAndCleanup/Main.lean). **Build** `Composition/`, `Complexity/` and `Main` after 10.

- [ ] **11.1** Formalize the order of choices in Table 3. Fix outer exponents, port and radii, geometry, estimator accuracy, correction depth and arity, gadget loss, grids and synchronization, then step and rational tolerances. Absorb all fixed cutoffs into padding. Check both `4(10τ)² < ρdec` and `(5τ)²/(2/5)² < ρcomp`.
- [ ] **11.2** Define `paperReduction.R` by deterministic enumeration of the finite construction. Use a fixed legal output on invalid source inputs. Prove all `GCircuit` invariants and uniform bounds, including width zero.
- [ ] **11.3** Define `paperReduction.D` by exact rational means of `X = 3x − 1`, rounding at one half, port and raw decoding and endpoint extraction. Prove agreement with the real-valued argument. Bound intermediate bit lengths and give total defaults outside the promise.
- [ ] **11.4** Count every node, auxiliary gate, comparison, branch, wire identifier, delimiter and rational parameter. Prove the required bound on `GCircuit.M` and polynomial annotated costs for both functions. Preserve the time bound for every typed assignment.
- [ ] **11.5 · M2** Use `exists_acceptable` with the chosen ε and δ. Prove `pcp_for_ppad_of_cited` with all four clauses for the same parameters. Audit each remaining use of a cited fact.
- [ ] **11.6 · M3** Encode instances and instance-assignment pairs as bit strings. Verify parsing, serialization, exact arithmetic, bounded iteration and finite searches against `Cslib.Turing.SingleTapeTM.PolyTimeComputable`. Supply polynomial overhead proofs and total behavior on malformed strings. Prove the machines compute exactly the constructed output circuit and decoded word on valid encodings.

**Exit.** The machine proofs use the same fixed parameters and algorithms as M2. A manually declared `TimeM.time` or computationally expensive operation hidden in `pure` cannot by itself establish M3.

### Phase 12 · Eliminate all external hypotheses · 93–98

**Read** [the eight precise propositions](PcpForPpadFormalizationAndCleanup/Cited.lean) and [Definition 14.1](paper/PCP-for-PPAD-readable.pdf#page=68). **Build** `External/`. Start 12.1 and 12.2 as early as possible. Each task is an independent proof project.

- [ ] **12.1 · BrouwerCube.** Prove a finite Sperner lemma, obtain approximate fixed points and pass to a limit by compactness, including dimension zero. Apply to the existing mesh theorem.
- [ ] **12.2 · MGGNumericalRadius.** Reconstruct the all-modulus Fourier argument referenced by the original. Prove the numerical-radius bound and instantiate both scales and the outer local code.
- [ ] **12.3 · FriedlSudanLowDegree.** Formalize the corrected scalar line test with uniform independent triples, including direction zero, dimension-independent constants and the required distance bound.
- [ ] **12.4 · ShalomDisplacement.** Prove the rank-two translation estimate for the specified finite semidirect products, including characteristic two.
- [ ] **12.5 · KazhdanEL.** Prove a uniform positive displacement constant for the specified elementary generators in each fixed rank at least three, and transport it to the inner affine walk.
- [ ] **12.6 · BGElementaryGap.** Prove the elementary-generator gap on prime-field special linear groups, or supply a fully verified expanding outer action with the required orbit bounds.
- [ ] **12.7 · TernaryGoldbachEventually.** Prove the eventual three-prime theorem, or construct admissible block sizes for every input while preserving quasilinear group order and the spectral and orbit guarantees.
- [ ] **12.8 · LinnikPowTwo.** Prove the polynomial bound for a prime congruent to one modulo the required power of two, or verify another field construction with suitable roots, arithmetic, field size and search time.
- [ ] **12.9 · M4** Remove the last citation argument from the main theorem. Check the exact closed type, the concrete machines and the transitive axiom dependencies.

**Exit.** Every external premise used by M4 is proved in Lean or eliminated by a verified replacement. A qualitative existence theorem alone cannot justify a polynomial search bound. Do not mark an unused original citation as proved when a replacement bypasses it.

### Phase 13 · Applications and extensions · 98–100

**Read** [original §11](paper/original/latex/sections/11-weak-nash.tex), [original Appendix A](paper/original/latex/sections/12-extensions.tex) and [revised §13](paper/latex/sec-consequences.tex). **Build** `Applications/` and `Extensions/`.

- [ ] **13.1** Define encoded search problems, deterministic polynomial-time many-one search reductions, PPAD hardness and completeness. Formalize the source-promise normalization and reduction composition.
- [ ] **13.2** Remove Boolean gates before changing tolerances. Prove the no-Boolean, fan-out-two and input-once Pure-Circuit interfaces, with witness conversion and failure accounting.
- [ ] **13.3** Prove weak approximate Nash hardness.
- [ ] **13.4** Prove relative approximate bimatrix Nash completeness, including membership.
- [ ] **13.5** Prove low-Gini course-allocation completeness, including membership.
- [ ] **13.6** Prove the approximate Fisher and exchange market results.
- [ ] **13.7** Prove the stationary stochastic-game results.
- [ ] **13.8** Prove the triangular zero-sum game results.
- [ ] **13.9** Prove the single-controller game results.
- [ ] **13.10** Prove approximate Hylland–Zeckhauser hardness.
- [ ] **13.11** Construct the full polynomial chart representation of the End-of-Line macrograph, including other paths and cycles.
- [ ] **13.12** Prove unrestricted ordered products and full logical recovery.
- [ ] **13.13** Prove prediction before target validation, including invalid proposed targets.
- [ ] **13.14 · M5** Discharge all additional dependencies of the applications, audit all original and revised statements against the Final Version and build the final PDF from the same checkout as the verified library.

**Exit.** Each application carries the original approximation conditions, rational witness bounds and verified reductions. Track its external dependencies separately from those of Theorem 2.7. Give the independent extensions their own appendix in the Final Version.

## Final Version workflow

### Write the mathematics from Lean

1. Read the implemented types, definitions and proof dependencies. State the problem, intuition, construction, assumptions and quantifier order in ordinary mathematical language. Explain why the key inequalities or invariants hold. Use the same constants, domains and edge cases as Lean. Keep tactic details in the code.
2. Give the reader an algorithm and a size and runtime argument wherever Lean constructs an algorithm. Separate existential witnesses in a correctness proof from values that the executable decoder must compute.
3. Give each mathematical statement a stable LaTeX label. Reuse an existing label when the statement agrees. For a changed statement, give it its own label and keep the correspondence to both references. Use the repository's `Paper:` docstring convention for the Final Version and link the statement back to its Lean declarations.
4. Include a short **Changes from the reference papers** entry whenever a proof, hypothesis, constant, algorithm or theorem statement changes. Explain the reason, the Lean result that validates it and the effect on callers. For a replacement, prove that all required guarantees survive and mark the superseded step as bypassed. A bypass is not a proof of the old lemma.
5. In intermediate PDFs, distinguish definitions, proved statements, conditional results and open goals. Name every remaining hypothesis on a conditional result. Keep a generated index and status table in the Final Version. A reader should be able to follow the argument without opening Lean.

Update these entries as their proofs land.

| Task | Reference | What the Final Version should explain |
|---|---|---|
| 0.1 | Revised Thm. 4.1 and Cor. 6.9 | [`lem:mean`](paper/PCP-for-PPAD-final.pdf#page=5) and [`cor:cube`](paper/PCP-for-PPAD-final.pdf#page=7) via `decoding_of_cone_bounds_in_cube` |
| 0.2 | Revised Appendix A and §12 | [`lem:quasilinear`](paper/PCP-for-PPAD-final.pdf#page=3) via `GCircuit.quasilinear` |
| 0.3, 11.1 | Revised Lemma 6.4 and Table 3 | [`lem:rational`](paper/PCP-for-PPAD-final.pdf#page=7) via `rational_budgets_satisfiable`, with upstream data still due in 11.1 |
| 1.1–1.6 | Appendix A and computational primitives | [Finite algorithms](paper/PCP-for-PPAD-final.pdf#page=11) and [machine scope](paper/PCP-for-PPAD-final.pdf#page=12) |
| 2.1–2.7 | Revised §7 | [Unified transcript proof](paper/PCP-for-PPAD-final.pdf#page=13) and [`full_macrograph`](paper/PCP-for-PPAD-final.pdf#page=15) |
| 3.1–3.3 | Original §§3, 6, 8, 9 and revised §5 | [Spectral bounds](paper/PCP-for-PPAD-final.pdf#page=16) and [the concrete replica walk](paper/PCP-for-PPAD-final.pdf#page=17) |
| 3.4 | Original §6 | [Sampling, confidence and support](paper/PCP-for-PPAD-final.pdf#page=18) |
| 10.2 | Original §6 and revised Eq. 5.2 | The exact slack used before and after rounding the tape law |
| 11.6 | Revised §14 | Which machines compute the encoded algorithms and where the polynomial overhead is proved |
| 12.1–12.9 | Revised Def. 14.1 | For each citation, the proof or replacement that removes the dependency |

### Keep the builds independent

Use Python 3.9+, latexmk, pdfLaTeX with Latin Modern, microtype and the standard LaTeX packages, and MuPDF's `mutool`. Run from the repository root.

```sh
paper/final/build.sh
lake build
lake env lean tests/Phase0.lean
lake env lean tests/Phases12.lean
lake env lean tests/Phase3.lean
lake env lean tests/Phase4.lean
lake env lean tests/Phase5.lean
paper/final/build.sh --check
git diff --check
```

Edit [the ledger](paper/final/proof-ledger.json) and `paper/final/sections/` together. The ledger's `depends` entries describe logical prerequisites or the planned route for open work. Its `scope` records qualifications and its `providers` assign fields to tasks. When adding or renaming tagged declarations, use `paper/final/build.sh --sync-declarations` instead of the first command and inspect the resulting ledger diff. For ordinary edits the build regenerates portable Lean links and both tables, then publishes only `paper/PCP-for-PPAD-final.pdf`. The check mode leaves tracked files untouched. It audits compiled declarations and fields, the two label inventories, source hashes and both rendered copies' Lean destinations. The read-only index check alone is `python3 paper/final/gen_lean_index.py --check` after typesetting.

Verify that both reference PDFs retain these SHA-256 digests, captured from the working tree when this roadmap was written.

```text
a7ab4d86183890be9bfaa845f2c0eddf4ba89956911fc8318c47ac35f504e84b  paper/original/paper.pdf
a2e242fe3007b1888d6b84bac63a078914a3ffe97a8b2477c492ad2d3e67bf53  paper/PCP-for-PPAD-readable.pdf
```

## Statement map

This is the initial cross-reference for all 91 original definitions, lemmas, propositions, theorems and corollaries. Rows group results that the readable revision combines. A destination may be a summary or a section. The Final Version's own correspondence table should add its exact label, Lean name, outstanding hypotheses and status for each result. Keep separate entries for unnumbered arguments such as the construction of the gadget and the proof of uniformity.

| Original source labels | Readable revision | Tasks |
|---|---|---|
| `def:eol`, `def:gcircuit` | [§2](paper/PCP-for-PPAD-readable.pdf#page=7), Defs. 2.1, 2.3, 2.5 and Appendix A | 0.2, 1.1 |
| `thm:main` | [Thm. 2.7](paper/PCP-for-PPAD-readable.pdf#page=9), §12 | 0.5, 11, 12.9 |
| `macro:prefixes`, `macro:prefix-uniqueness` | [Def. 7.1 and Lemma 7.2](paper/PCP-for-PPAD-readable.pdf#page=34) | 2.1–2.3 |
| `macro:boundaries`, `macro:local-edges`, `lem:macrograph` | [7.3–7.6](paper/PCP-for-PPAD-readable.pdf#page=36) | 2.4–2.7 |
| `oc:expansion` | [Lemma 8.2](paper/PCP-for-PPAD-readable.pdf#page=44) | 3, 5.1–5.2 |
| `oc:local-agreement`, `oc:systematic`, `oc:full-proximity`, `oc:one-axis`, `oc:near-code`, `thm:outer-codes` | [Thm. 8.3](paper/PCP-for-PPAD-readable.pdf#page=45) | 5.3–5.4 |
| `lem:outer-uncertainty` | Lemma 8.4 | 5.5 |
| `op:full-operation`, `op:scalar-programs`, `op:scratch-restoration`, `lem:outer-fill` | [Lemma 8.5](paper/PCP-for-PPAD-readable.pdf#page=46) | 6.1–6.2 |
| `lem:outer-wiring` | Lemmas 8.1 and 8.6 | 6.3 |
| `oe:derivative-closure`, `oe:preparation`, `oe:valid-testing`, `thm:outer-representation` | [9.1–9.4](paper/PCP-for-PPAD-readable.pdf#page=48) | 6.4–6.6 |
| `thm:port-gadget` | [Thm. 10.1](paper/PCP-for-PPAD-readable.pdf#page=51) | 7–9 |
| `out:flags`, `out:validation`, `out:average-correction` | [§12](paper/PCP-for-PPAD-readable.pdf#page=57), ingredient B | 10.1 |
| `out:walk`, `out:tapes`, `out:routing` | [§5](paper/PCP-for-PPAD-readable.pdf#page=20), §12 | 3.4, 10.2–10.3 |
| `out:direct-cone`, `out:charges` | [Lemma 5.1](paper/PCP-for-PPAD-readable.pdf#page=23), Lemmas 6.2–6.4 | 0.3, 10.3–10.6 |
| `out:coarse-sync`, `out:fine-residual`, `out:clip-mean` | [Lemma 6.1](paper/PCP-for-PPAD-readable.pdf#page=24), 6.5–6.9 | 0.1, 3.3, 10.4–10.7 |
| `out:totality` | [Lemma 11.1](paper/PCP-for-PPAD-readable.pdf#page=56) | 11.5, 12.1 |
| `ia:validity`, `ia:extended-path`, `ia:path-endpoints` | [Lemma 10.2](paper/PCP-for-PPAD-readable.pdf#page=53) | 7.1 |
| `ia:cyclic-lift`, `ia:linear-tool`, `ia:clock-formula`, `ia:derivative-closure`, `ia:port-ancestry`, `ia:placements` | §10, inner algebra and tags | 7.2–7.3 |
| `ia:projection`, `ia:stacks`, `ia:exact-validator`, `ia:evolution`, `ia:source-data`, `lem:inner-algebra-interface` | §10, input to Lemma 10.3 | 7.4–7.5 |
| `ib:affine-expansion`, `ib:row-extension`, `ib:vector-ld`, `ib:axis-replacement`, `ib:tester` | [Lemma 10.3](paper/PCP-for-PPAD-readable.pdf#page=54) | 8.1–8.3 |
| `ib:one-axis-support`, `ib:two-axis-support`, `ib:inner-table-prediction`, `ib:bit-simulation`, `ib:average-correction`, `ib:all-branch-density`, `ib:neighbors` | Lemma 10.3, correction and query guarantees | 8.3–8.4 |
| `ib:global-recovery`, `lem:inner-binary-interface` | Lemma 10.3 and Thm. 10.1 | 8.5 |
| `prop:dummy-port`, `ig:virtual-source`, `ig:validation` | Prop. 10.4 and Thm. 10.1 | 9.1–9.5 |
| `thm:geometry`, `geo:separation`, `geo:projection`, `geo:interface` | [Thm. 4.1](paper/PCP-for-PPAD-readable.pdf#page=17) | 4.1–4.4 |
| `geo:access-contract`, `lem:geometric-procedures`, `geo:coverage`, `geo:stability` | [Def. 4.2 and Lemma 4.3](paper/PCP-for-PPAD-readable.pdf#page=18) | 4.5–4.6 |
| `lem:application-circuits`, `lem:application-pure-circuit` | [Lemmas 13.1–13.2](paper/PCP-for-PPAD-readable.pdf#page=60) | 13.1–13.2 |
| `cor:weak-nash`, `cor:relative-nash`, `cor:course-allocation`, `cor:market-hardness` | [Table 4](paper/PCP-for-PPAD-readable.pdf#page=61), first four rows | 13.3–13.6 |
| `cor:stationary-game-hardness`, `cor:triangle-stationary-hardness`, `cor:single-controller-hardness`, `cor:hz-hardness` | Table 4, last four rows | 13.7–13.10 |
| `ia:eol-algebra-interface`, `ib:all-pairs-interface`, `ib:proposal-validation` | No dedicated counterpart. Add to the Final Version's extensions appendix. | 13.11–13.13 |

## Verification for each increment

- [ ] Check the changed Lean module with `lake env lean path/to/File.lean`, import it from the library root, then run `lake build` and `git diff --check`. Preserve the shared dependency pins and caches.
- [ ] Require no `sorry`, `admit`, project axioms or untracked assumptions. Check the exact exported theorem types as well as `#print axioms`. An explicit argument such as `CitedTheorems` does not appear in the axiom report. Allow only `propext`, `Classical.choice` and `Quot.sound`.
- [ ] Run the appropriate regression cases below. Use small instances to catch mistakes, and prove the general result in Lean.
- [ ] Build the Final Version, check its index, test both directions of the links and confirm the two reference papers and their sources are untouched. Add the checks to CI as their infrastructure becomes available.
- [ ] Update the task, dependency ledger and milestone status together. Record the new Lean declaration, its Final Version label and any hypotheses still in use.

| Area | Regression cases |
|---|---|
| Encodings and macrograph | Zero, powers of two, the 58-bit example, repeated outputs, high fan-out, occupied zero bits, failed comparisons and all four boundaries |
| Expanders and geometry | Modulus one, composite moduli, repeated labels, straight segments, fillets, cycles, source vertical, upper-face clipping and threshold equality |
| Coding and sampling | Zero and concentrated errors, repeated queries, distinct choices on uncertain sites, unused branches, tape rationalization and unequal port lengths |
| Circuits and soundness | Strict Less and weak Boolean thresholds, arbitrary inactive outputs, overloaded cohorts, failed extraction gates and concentrated failures |
| Decoding and complexity | Half-threshold ties, long denominators, corrupted blocks, invalid encodings, exact bit counts and agreement between the typed and encoded algorithms |
