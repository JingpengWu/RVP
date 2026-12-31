# Correspondence with arXiv:2611.01004v3

[Main theorem](Main.lean#L136) · [Statement](Main.lean#L26-L75) · [Build instructions](README.md#verify-from-source)

The table gives the primary declarations checked by [NumberedPaperAudit](Verification/NumberedPaperAudit.lean) and selected additional proofs or estimates. Its links use the printed page numbers in the [51-page v3 manuscript](https://arxiv.org/pdf/2611.01004v3). The numbered audit also checks 19 supporting declarations and the placement of 18 uniform bounds before the data in Sections 4 and 5.

| Result | Page | Revised HFM declaration | Additional proof or estimate |
| --- | ---: | --- | --- |
| [Thm. 1.1](https://arxiv.org/pdf/2611.01004v3#page=3) | 3 | [`HFM.Revised.theorem_1_1_manuscript`](HFM/Revised/Main.lean#L23) | [Theorem 1.1](Main.lean#L136) |
| [Lem. 2.1](https://arxiv.org/pdf/2611.01004v3#page=7) | 7 | [`HFM.Revised.Numbered.lemma_2_1`](HFM/Revised/Numbered/Field.lean#L39) |  |
| [Prop. 2.2](https://arxiv.org/pdf/2611.01004v3#page=8) | 8 | [`HFM.Revised.Numbered.proposition_2_2`](HFM/Revised/Numbered/Continuation.lean#L32) | [Local construction](PaperDetails.lean#L4417) |
| [Lem. 3.1](https://arxiv.org/pdf/2611.01004v3#page=10) | 10 | [`HFM.Revised.Numbered.lemma_3_1`](HFM/Revised/Numbered/Geometry.lean#L22) |  |
| [Prop. 3.2](https://arxiv.org/pdf/2611.01004v3#page=11) | 11 | [`HFM.Revised.Numbered.Essential.proposition_3_2`](HFM/Revised/Numbered/Essential.lean#L11) |  |
| [Lem. 3.3](https://arxiv.org/pdf/2611.01004v3#page=13) | 13 | [`HFM.Revised.Numbered.Essential.lemma_3_3`](HFM/Revised/Numbered/Essential.lean#L27) |  |
| [Lem. 3.4](https://arxiv.org/pdf/2611.01004v3#page=13) | 13 | [`HFM.Revised.Numbered.lemma_3_4`](HFM/Revised/Numbered/Static.lean#L11) |  |
| [Lem. 3.5](https://arxiv.org/pdf/2611.01004v3#page=14) | 14 | [`HFM.Revised.Numbered.lemma_3_5`](HFM/Revised/Numbered/Static.lean#L18) |  |
| [Prop. 3.6](https://arxiv.org/pdf/2611.01004v3#page=16) | 16 | [`HFM.Revised.Numbered.Essential.proposition_3_6`](HFM/Revised/Numbered/Essential.lean#L43) |  |
| [Lem. 3.7](https://arxiv.org/pdf/2611.01004v3#page=19) | 19 | [`HFM.Revised.Numbered.Essential.lemma_3_7`](HFM/Revised/Numbered/Essential.lean#L64) |  |
| [Lem. 3.8](https://arxiv.org/pdf/2611.01004v3#page=21) | 21 | [`HFM.Revised.Numbered.Essential.lemma_3_8`](HFM/Revised/Numbered/Essential.lean#L79) |  |
| [Lem. 4.1](https://arxiv.org/pdf/2611.01004v3#page=22) | 22 | [`HFM.Revised.Numbered.Family.lemma_4_1`](HFM/Revised/Numbered/FamilySpatial.lean#L12) |  |
| [Lem. 4.2](https://arxiv.org/pdf/2611.01004v3#page=23) | 23 | [`HFM.Revised.Numbered.Family.lemma_4_2`](HFM/Revised/Numbered/FamilySpatial.lean#L50) |  |
| [Lem. 4.3](https://arxiv.org/pdf/2611.01004v3#page=24) | 24 | [`HFM.Revised.Numbered.Family.lemma_4_3`](HFM/Revised/Numbered/FamilySpatial.lean#L63) |  |
| [Prop. 4.4](https://arxiv.org/pdf/2611.01004v3#page=25) | 25 | [`HFM.Revised.Numbered.proposition_4_4`](HFM/Revised/Numbered/Relativistic.lean#L17) |  |
| [Cor. 4.5](https://arxiv.org/pdf/2611.01004v3#page=27) | 27 | [`HFM.Revised.Numbered.Family.corollary_4_5`](HFM/Revised/Numbered/FamilySpatial.lean#L86) |  |
| [Lem. 4.6](https://arxiv.org/pdf/2611.01004v3#page=29) | 29 | [`HFM.Revised.Numbered.Family.lemma_4_6`](HFM/Revised/Numbered/FamilyAction.lean#L12) |  |
| [Lem. 4.7](https://arxiv.org/pdf/2611.01004v3#page=30) | 30 | [`HFM.Revised.Numbered.Family.lemma_4_7`](HFM/Revised/Numbered/FamilyAction.lean#L42) |  |
| [Lem. 4.8](https://arxiv.org/pdf/2611.01004v3#page=31) | 31 | [`HFM.Revised.Numbered.Family.lemma_4_8`](HFM/Revised/Numbered/FamilyAction.lean#L56) |  |
| [Lem. 4.9](https://arxiv.org/pdf/2611.01004v3#page=33) | 33 | [`HFM.Revised.Numbered.Family.lemma_4_9`](HFM/Revised/Numbered/FamilyMoments.lean#L12) |  |
| [Lem. 4.10](https://arxiv.org/pdf/2611.01004v3#page=34) | 34 | [`HFM.Revised.Numbered.Family.lemma_4_10`](HFM/Revised/Numbered/FamilyMoments.lean#L29) |  |
| [Prop. 4.11](https://arxiv.org/pdf/2611.01004v3#page=36) | 36 | [`HFM.Revised.Numbered.Family.proposition_4_11`](HFM/Revised/Numbered/FamilyMoments.lean#L47) | [Estimate (4.39)](V3/Moment439.lean#L287) |
| [Lem. 5.1](https://arxiv.org/pdf/2611.01004v3#page=37) | 37 | [`HFM.Revised.Numbered.Family.lemma_5_1`](HFM/Revised/Numbered/FamilyTails.lean#L12) |  |
| [Lem. 5.2](https://arxiv.org/pdf/2611.01004v3#page=37) | 37 | [`HFM.Revised.Numbered.Family.lemma_5_2`](HFM/Revised/Numbered/FamilyTails.lean#L34) | [Estimate (5.5)](V3/Lattice55.lean#L109) |
| [Lem. 5.3](https://arxiv.org/pdf/2611.01004v3#page=39) | 39 | [`HFM.Revised.Numbered.Family.lemma_5_3`](HFM/Revised/Numbered/FamilyTails.lean#L50) |  |
| [Lem. 5.4](https://arxiv.org/pdf/2611.01004v3#page=40) | 40 | [`HFM.Revised.Numbered.Family.lemma_5_4`](HFM/Revised/Numbered/FamilyTails.lean#L92) |  |
| [Prop. 5.5](https://arxiv.org/pdf/2611.01004v3#page=40) | 40 | [`HFM.Revised.Numbered.proposition_5_5`](HFM/Revised/Numbered/Relativistic.lean#L118) | [Action argument](Action41.lean#L921) |
| [Lem. 6.1](https://arxiv.org/pdf/2611.01004v3#page=42) | 42 | [`HFM.Revised.Numbered.lemma_6_1`](HFM/Revised/Numbered.lean#L18) |  |
| [Prop. 6.2](https://arxiv.org/pdf/2611.01004v3#page=43) | 43 | [`HFM.Revised.Numbered.proposition_6_2`](HFM/Revised/Numbered/Uniform.lean#L107) | [Continuation](Page44.lean#L2847) |
| [Lem. 6.3](https://arxiv.org/pdf/2611.01004v3#page=44) | 44 | [`HFM.Revised.Numbered.lemma_6_3`](HFM/Revised/Numbered/Nonrelativistic.lean#L101) | [Mass action](Steps45.lean#L762) |
| [Prop. 6.4](https://arxiv.org/pdf/2611.01004v3#page=46) | 46 | [`HFM.Revised.Numbered.proposition_6_4`](HFM/Revised/Numbered/Nonrelativistic.lean#L160) | [Momentum bound](Steps45.lean#L1184) |
| [Lem. 6.5](https://arxiv.org/pdf/2611.01004v3#page=48) | 48 | [`HFM.Revised.Numbered.lemma_6_5`](HFM/Revised/Numbered/Nonrelativistic.lean#L189) | [Exterior estimate](V3Local/Mass.lean#L54) |
| [Lem. 6.6](https://arxiv.org/pdf/2611.01004v3#page=49) | 49 | [`HFM.Revised.Numbered.lemma_6_6`](HFM/Revised/Numbered/Continuation.lean#L62) | [Spatial truncation](Page44.lean#L2912) |

## Theorem 1.1

[The statement](Main.lean#L26-L75) takes the initial value at time zero, imposes the equation and regularity on each closed interval, and quantifies over functions on the entire nonnegative time axis. [Absolute convergence](V3/ArXivV3.lean#L178) follows from the stated bounds. [Uniqueness across admissible weights](Theorem11.lean#L113) uses the componentwise minimum of the two exponent pairs.

[The equivalences](Main.lean#L79-L133) identify the initial data and candidates and relate the public statement to the complete type of [the revised HFM theorem](HFM/Revised/Main.lean#L23). The earlier `HFM.theorem_1_1` has a stronger derivative hypothesis. An [explicit example](V3/Application.lean#L15) satisfies (1.5), has infinite mass and infinite initial energy density at every spatial point, and violates that earlier hypothesis for all admissible exponents.

## Proof structure and scope

- The [relativistic construction](PaperDetails.lean#L2521) and [nonrelativistic construction](Page44.lean) regularize the kernel and pass to limits. Both continuation arguments use local estimates. The public proof avoids the earlier global existence entry points.
- The relativistic argument uses [the joint bound (4.39)](V3/Moment439.lean#L287), [the full spatial exponent in (5.5)](V3/Lattice55.lean#L109) and [the derivative identity (5.16)](V3/Action516.lean#L367).
- In Section 6 the public proof uses [the high-momentum decay (6.12)](V3/Tail612.lean#L82), [the mass action (6.14)](PaperDetails.lean#L4288), [the sign (6.15)](PaperDetails.lean#L3956), [the angular estimates](PaperDetails.lean#L3656) and [the first-crossing argument](V3Local/Stopping.lean). The final limit uses [a single spatial cutoff sequence](V3/SingleCutoff.lean). The argument uses Borel labels. [ActiveScope](V3/ActiveScope.lean) and [Tail](V3Local/Tail.lean) treat Lebesgue labels under their stated flow and integral hypotheses.
- The public proof and the HFM proofs share many lemmas. Some calculations use alternative arguments. For instance, [(4.7)](PaperDetails.lean#L2637), [(4.32)](PaperDetails.lean#L3414), [(5.4)](PaperDetails.lean#L3428) and [(6.16)](PaperDetails.lean#L3633) have separate proofs. Their named declarations are outside the public proof's dependency chain.

The `reachable` and `separate` labels in the numbered audit refer to the HFM pointwise theorem `HFM.Revised.theorem_1_1`. [Verification.lean](Verification.lean) separately examines the proof of `RVP.theorem_1_1`. The table is an index of formal results. It excludes Remarks 1.2–1.4, in particular the attractive system and the Vlasov–Maxwell discussion.
