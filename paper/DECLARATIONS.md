# Declaration index

Lean reports **2,222 declarations** in the library, including elaborator-generated names. This index covers all **1,137** with source locations. The companion names **311 distinct declarations** directly. The remaining rows include local lemmas, auxiliary definitions and generated eliminators.

The left column links to the source range Lean recorded. The right column links to explicit mentions in the companion. For supporting declarations the section heading gives the surrounding argument. Names omit the common `DFVS.` prefix. The audit also checks declarations without source locations.

Regenerate this file with `./paper/build.sh`.

## [2. Extremal depths and the separator sweep](layers.tex)

### [Basic](../DFVS/Basic.lean)

| Lean declaration | Companion |
|---|---|
| [`Pos`](../DFVS/Basic.lean#L12-L13) | [layers L14](layers.tex#L14) |
| [`FVS`](../DFVS/Basic.lean#L15-L15) | [layers L19](layers.tex#L19) |
| [`Pos.mono`](../DFVS/Basic.lean#L17-L20) | [layers L26](layers.tex#L26) |
| [`Pos.left`](../DFVS/Basic.lean#L22-L25) | §2 |
| [`Pos.right`](../DFVS/Basic.lean#L27-L30) | §2 |
| [`Pos.trans`](../DFVS/Basic.lean#L32-L33) | §2 |
| [`FVS.mono`](../DFVS/Basic.lean#L35-L36) | §2 |
| [`Reach`](../DFVS/Basic.lean#L41-L42) | [layers L20](layers.tex#L20) |
| [`mem_Reach`](../DFVS/Basic.lean#L44-L45) | §2 |
| [`front`](../DFVS/Basic.lean#L51-L52) | [layers L117](layers.tex#L117), [reachscan L77](reachscan.tex#L77) |
| [`mem_front`](../DFVS/Basic.lean#L54-L55) | §2 |
| [`Sep`](../DFVS/Basic.lean#L57-L58) | [layers L116](layers.tex#L116) |
| [`Important`](../DFVS/Basic.lean#L60-L63) | [layers L121](layers.tex#L121) |
| [`front_anti`](../DFVS/Basic.lean#L65-L69) | §2 |
| [`maximal_region`](../DFVS/Basic.lean#L72-L93) | [layers L135](layers.tex#L135) |
| [`dominates`](../DFVS/Basic.lean#L95-L97) | [cuts L167](cuts.tex#L167), [guide L23](guide.tex#L23), [layers L135](layers.tex#L135) |

### [Depth](../DFVS/Depth.lean)

| Lean declaration | Companion |
|---|---|
| [`layer`](../DFVS/Depth.lean#L19-L20) | §2 |
| [`active`](../DFVS/Depth.lean#L22-L23) | §2 |
| [`block`](../DFVS/Depth.lean#L25-L26) | §2 |
| [`mem_layer`](../DFVS/Depth.lean#L28-L29) | §2 |
| [`mem_active`](../DFVS/Depth.lean#L31-L32) | §2 |
| [`mem_block`](../DFVS/Depth.lean#L34-L35) | §2 |
| [`Compatible`](../DFVS/Depth.lean#L37-L38) | [layers L50](layers.tex#L50) |
| [`IsDepth.mk`](../DFVS/Depth.lean#L40-L40) | §2 |
| [`IsDepth`](../DFVS/Depth.lean#L40-L43) | [layers L50](layers.tex#L50) |
| [`IsDepth.casesOn`](../DFVS/Depth.lean#L40-L43) | §2 |
| [`IsDepth.rec`](../DFVS/Depth.lean#L40-L43) | §2 |
| [`IsDepth.recOn`](../DFVS/Depth.lean#L40-L43) | §2 |
| [`IsDepth.positive`](../DFVS/Depth.lean#L41-L41) | §2 |
| [`IsDepth.compat`](../DFVS/Depth.lean#L42-L42) | §2 |
| [`IsDepth.prev`](../DFVS/Depth.lean#L43-L43) | §2 |
| [`IsDepth.le`](../DFVS/Depth.lean#L45-L53) | [layers L71](layers.tex#L71) |
| [`IsDepth.unique`](../DFVS/Depth.lean#L55-L57) | [layers L71](layers.tex#L71) |
| [`IsDepth.ancestor`](../DFVS/Depth.lean#L59-L70) | [guide L25](guide.tex#L25), [layers L104](layers.tex#L104) |
| [`IsDepth.height`](../DFVS/Depth.lean#L72-L88) | [layers L107](layers.tex#L107) |
| [`Extremal.mk`](../DFVS/Depth.lean#L91-L91) | §2 |
| [`Extremal`](../DFVS/Depth.lean#L91-L94) | §2 |
| [`Extremal.casesOn`](../DFVS/Depth.lean#L91-L94) | §2 |
| [`Extremal.rec`](../DFVS/Depth.lean#L91-L94) | §2 |
| [`Extremal.recOn`](../DFVS/Depth.lean#L91-L94) | §2 |
| [`Extremal.positive`](../DFVS/Depth.lean#L92-L92) | §2 |
| [`Extremal.minimal`](../DFVS/Depth.lean#L93-L93) | §2 |
| [`ranking_exists`](../DFVS/Depth.lean#L97-L110) (private) | §2 |
| [`extremal_exists`](../DFVS/Depth.lean#L112-L124) | [layers L89](layers.tex#L89) |
| [`Extremal.rigid`](../DFVS/Depth.lean#L128-L156) | [guide L25](guide.tex#L25), [layers L97](layers.tex#L97) |

### [Exchange](../DFVS/Exchange.lean)

| Lean declaration | Companion |
|---|---|
| [`Pos.hit`](../DFVS/Exchange.lean#L16-L31) | [layers L29](layers.tex#L29), [layers L56](layers.tex#L56), [layers L179](layers.tex#L179) |
| [`Compatible.fvs`](../DFVS/Exchange.lean#L35-L42) | [layers L54](layers.tex#L54), [layers L186](layers.tex#L186) |
| [`Processed`](../DFVS/Exchange.lean#L45-L46) | [layers L139](layers.tex#L139) |
| [`Processed.advance`](../DFVS/Exchange.lean#L50-L59) | [layers L146](layers.tex#L146) |
| [`boundary`](../DFVS/Exchange.lean#L62-L63) (private) | §2 |
| [`boundary_sub`](../DFVS/Exchange.lean#L65-L66) (private) | §2 |
| [`boundary_walk`](../DFVS/Exchange.lean#L68-L82) (private) | §2 |
| [`boundary_sep`](../DFVS/Exchange.lean#L84-L98) (private) | §2 |
| [`restored_mem`](../DFVS/Exchange.lean#L100-L117) (private) | §2 |
| [`push_layer`](../DFVS/Exchange.lean#L121-L161) | [guide L27](guide.tex#L27), [layers L187](layers.tex#L187) |

### [Layers](../DFVS/Layers.lean)

| Lean declaration | Companion |
|---|---|
| [`Sweep.mk`](../DFVS/Layers.lean#L17-L17) | §2 |
| [`Sweep.mk.noConfusion`](../DFVS/Layers.lean#L17-L17) | §2 |
| [`Sweep`](../DFVS/Layers.lean#L17-L32) | [layers L212](layers.tex#L212) |
| [`Sweep.casesOn`](../DFVS/Layers.lean#L17-L32) | §2 |
| [`Sweep.noConfusion`](../DFVS/Layers.lean#L17-L32) | §2 |
| [`Sweep.rec`](../DFVS/Layers.lean#L17-L32) | §2 |
| [`Sweep.recOn`](../DFVS/Layers.lean#L17-L32) | §2 |
| [`Sweep.ρ`](../DFVS/Layers.lean#L18-L18) | §2 |
| [`Sweep.H`](../DFVS/Layers.lean#L19-L19) | §2 |
| [`Sweep.C`](../DFVS/Layers.lean#L20-L20) | §2 |
| [`Sweep.positive`](../DFVS/Layers.lean#L21-L21) | §2 |
| [`Sweep.bounded`](../DFVS/Layers.lean#L22-L22) | §2 |
| [`Sweep.height`](../DFVS/Layers.lean#L23-L23) | §2 |
| [`Sweep.layers`](../DFVS/Layers.lean#L24-L24) | §2 |
| [`Sweep.start`](../DFVS/Layers.lean#L25-L25) | §2 |
| [`Sweep.anti`](../DFVS/Layers.lean#L26-L26) | §2 |
| [`Sweep.budget`](../DFVS/Layers.lean#L27-L27) | §2 |
| [`Sweep.disjoint`](../DFVS/Layers.lean#L28-L28) | §2 |
| [`Sweep.fvs`](../DFVS/Layers.lean#L29-L29) | §2 |
| [`Sweep.depth`](../DFVS/Layers.lean#L30-L30) | §2 |
| [`Sweep.step`](../DFVS/Layers.lean#L31-L31) | §2 |
| [`finish_sweep`](../DFVS/Layers.lean#L36-L79) (private) | §2 |
| [`sweep_exists`](../DFVS/Layers.lean#L83-L90) | [algorithm L214](algorithm.tex#L214), [guide L27](guide.tex#L27), [layers L211](layers.tex#L211) |
| [`Sweep.deleted`](../DFVS/Layers.lean#L96-L98) | [layers L221](layers.tex#L221) |
| [`Sweep.deleted_card`](../DFVS/Layers.lean#L100-L102) | [layers L221](layers.tex#L221) |
| [`Sweep.no_arc`](../DFVS/Layers.lean#L104-L111) | [layers L212](layers.tex#L212) |
| [`Sweep.recover`](../DFVS/Layers.lean#L115-L138) | [guide L29](guide.tex#L29), [layers L237](layers.tex#L237) |

## [3. Enumerating cuts and counting terminal traces](cuts.tex)

### [Boundary](../DFVS/Boundary.lean)

| Lean declaration | Companion |
|---|---|
| [`Cut.boundary`](../DFVS/Boundary.lean#L17-L20) | §3 |
| [`Cut.mem_boundary`](../DFVS/Boundary.lean#L22-L31) | §3 |
| [`Cut.cost`](../DFVS/Boundary.lean#L35-L36) | §3 |
| [`Cut.closedOut`](../DFVS/Boundary.lean#L38-L39) (private) | §3 |
| [`Cut.mem_closedOut`](../DFVS/Boundary.lean#L41-L43) (private) | §3 |
| [`Cut.closedOut_card`](../DFVS/Boundary.lean#L45-L50) (private) | §3 |
| [`Cut.closedOut_mono`](../DFVS/Boundary.lean#L52-L56) (private) | §3 |
| [`Cut.closedOut_union`](../DFVS/Boundary.lean#L58-L68) (private) | §3 |
| [`Cut.inter_card_modular`](../DFVS/Boundary.lean#L71-L77) (private) | §3 |
| [`Cut.submodular`](../DFVS/Boundary.lean#L79-L89) | [cuts L49](cuts.tex#L49) |
| [`Cut.Farthest`](../DFVS/Boundary.lean#L93-L94) | §3 |
| [`Cut.minSide`](../DFVS/Boundary.lean#L96-L112) | §3 |
| [`Cut.farthest_le`](../DFVS/Boundary.lean#L114-L118) | §3 |

### [MinCutTree](../DFVS/MinCutTree.lean)

| Lean declaration | Companion |
|---|---|
| [`Cut.Legal`](../DFVS/MinCutTree.lean#L24-L25) | [cuts L53](cuts.tex#L53) |
| [`Cut.Internal`](../DFVS/MinCutTree.lean#L28-L29) | [cuts L67](cuts.tex#L67) |
| [`Cut.price`](../DFVS/MinCutTree.lean#L31-L31) | §3 |
| [`Cut.price_eq`](../DFVS/MinCutTree.lean#L33-L34) | §3 |
| [`Cut.Cover`](../DFVS/MinCutTree.lean#L36-L40) | §3 |
| [`Cut.Req`](../DFVS/MinCutTree.lean#L44-L45) | [cuts L105](cuts.tex#L105), [flow L75](flow.tex#L75) |
| [`Cut.Req.join`](../DFVS/MinCutTree.lean#L50-L59) (private) | §3 |
| [`Cut.Req.meet`](../DFVS/MinCutTree.lean#L62-L69) (private) | §3 |
| [`Cut.Query`](../DFVS/MinCutTree.lean#L73-L73) | §3 |
| [`Cut.QuerySpec`](../DFVS/MinCutTree.lean#L75-L81) | §3 |
| [`Cut.minimizers`](../DFVS/MinCutTree.lean#L87-L90) (private) | §3 |
| [`Cut.mem_minimizers`](../DFVS/MinCutTree.lean#L92-L96) (private) | §3 |
| [`Cut.union_minimizers`](../DFVS/MinCutTree.lean#L98-L116) (private) | §3 |
| [`Cut.farQuery`](../DFVS/MinCutTree.lean#L118-L121) | [flow L101](flow.tex#L101) |
| [`Cut.farQuery_spec`](../DFVS/MinCutTree.lean#L123-L151) | [cuts L115](cuts.tex#L115) |
| [`Cut.firstVertex`](../DFVS/MinCutTree.lean#L154-L156) | §3 |
| [`Cut.firstVertex_spec`](../DFVS/MinCutTree.lean#L159-L173) | §3 |
| [`Cut.SearchResult.mk`](../DFVS/MinCutTree.lean#L177-L177) | §3 |
| [`Cut.SearchResult.mk.noConfusion`](../DFVS/MinCutTree.lean#L177-L177) | §3 |
| [`Cut.SearchResult`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.casesOn`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.noConfusion`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.rec`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.recOn`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.family`](../DFVS/MinCutTree.lean#L178-L178) | §3 |
| [`Cut.SearchResult.calls`](../DFVS/MinCutTree.lean#L179-L179) | §3 |
| [`Cut.search`](../DFVS/MinCutTree.lean#L184-L199) | §3 |
| [`Cut.search_bounds`](../DFVS/MinCutTree.lean#L202-L220) | [cuts L151](cuts.tex#L151) |
| [`Cut.search_cover`](../DFVS/MinCutTree.lean#L224-L300) | [cuts L151](cuts.tex#L151) |
| [`Cut.smallSides`](../DFVS/MinCutTree.lean#L302-L303) | §3 |
| [`Cut.smallSides_spec`](../DFVS/MinCutTree.lean#L305-L317) | [algorithm L270](algorithm.tex#L270), [cuts L152](cuts.tex#L152) |

### [Enumerate](../DFVS/Enumerate.lean)

| Lean declaration | Companion |
|---|---|
| [`Cut.sides`](../DFVS/Enumerate.lean#L22-L23) | §3 |
| [`Cut.sides_card`](../DFVS/Enumerate.lean#L25-L26) | §3 |
| [`Cut.sides_cover`](../DFVS/Enumerate.lean#L28-L29) | §3 |
| [`Cut.cover_exists`](../DFVS/Enumerate.lean#L31-L33) | §3 |
| [`Cut.residual`](../DFVS/Enumerate.lean#L36-L36) | §3 |
| [`Cut.pos_residual`](../DFVS/Enumerate.lean#L39-L48) | §3 |
| [`Cut.reach_residual`](../DFVS/Enumerate.lean#L50-L60) | §3 |
| [`Cut.src_reach`](../DFVS/Enumerate.lean#L63-L64) | §3 |
| [`Cut.reach_step`](../DFVS/Enumerate.lean#L67-L73) | §3 |
| [`Cut.boundary_reach`](../DFVS/Enumerate.lean#L75-L79) | [cuts L84](cuts.tex#L84) |
| [`Cut.reach_internal`](../DFVS/Enumerate.lean#L81-L98) | §3 |
| [`Cut.boundary_disjoint`](../DFVS/Enumerate.lean#L100-L102) | §3 |
| [`Cut.reach_projection`](../DFVS/Enumerate.lean#L104-L116) | [cuts L84](cuts.tex#L84) |
| [`Cut.internal_projection`](../DFVS/Enumerate.lean#L118-L123) | [cuts L85](cuts.tex#L85) |
| [`Cut.price_projection`](../DFVS/Enumerate.lean#L125-L129) | [cuts L85](cuts.tex#L85) |
| [`Cut.legal_reach`](../DFVS/Enumerate.lean#L132-L134) | §3 |
| [`Cut.to_front`](../DFVS/Enumerate.lean#L136-L142) (private) | §3 |
| [`Cut.from_front`](../DFVS/Enumerate.lean#L144-L150) (private) | §3 |
| [`Cut.front_subset`](../DFVS/Enumerate.lean#L152-L155) (private) | §3 |
| [`Cut.legal_front`](../DFVS/Enumerate.lean#L157-L163) (private) | §3 |
| [`Cut.boundary_sep`](../DFVS/Enumerate.lean#L165-L175) | §3 |
| [`Cut.important_boundary`](../DFVS/Enumerate.lean#L177-L181) | [cuts L193](cuts.tex#L193) |
| [`Cut.realized`](../DFVS/Enumerate.lean#L183-L212) | [cuts L194](cuts.tex#L194) |
| [`Cut.pool`](../DFVS/Enumerate.lean#L215-L216) | §3 |
| [`Cut.pool_card`](../DFVS/Enumerate.lean#L218-L219) | [algorithm L44](algorithm.tex#L44) |
| [`Cut.pool_sep`](../DFVS/Enumerate.lean#L221-L223) | §3 |
| [`Cut.important_tie`](../DFVS/Enumerate.lean#L227-L240) (private) | §3 |
| [`Cut.smallFilter`](../DFVS/Enumerate.lean#L244-L248) | §3 |
| [`Cut.smallFilter_spec`](../DFVS/Enumerate.lean#L250-L270) | [algorithm L43](algorithm.tex#L43), [cuts L205](cuts.tex#L205), [guide L23](guide.tex#L23) |
| [`separators`](../DFVS/Enumerate.lean#L277-L281) | §3 |
| [`mem_separators`](../DFVS/Enumerate.lean#L283-L289) | §3 |
| [`important_count`](../DFVS/Enumerate.lean#L292-L298) | [cuts L194](cuts.tex#L194), [guide L23](guide.tex#L23) |
| [`card_separators`](../DFVS/Enumerate.lean#L300-L303) | §3 |

### [Candidate](../DFVS/Candidate.lean)

| Lean declaration | Companion |
|---|---|
| [`Cut.Feasible`](../DFVS/Candidate.lean#L17-L18) | §3 |
| [`Cut.gateSides`](../DFVS/Candidate.lean#L20-L24) | [cuts L214](cuts.tex#L214) |
| [`Cut.mem_gateSides`](../DFVS/Candidate.lean#L26-L30) | §3 |
| [`Cut.gate_dominates`](../DFVS/Candidate.lean#L32-L44) | [cuts L223](cuts.tex#L223) |
| [`Cut.projected`](../DFVS/Candidate.lean#L46-L51) | §3 |
| [`Cut.gateSides_card`](../DFVS/Candidate.lean#L53-L63) | §3 |
| [`Cut.source_clean`](../DFVS/Candidate.lean#L65-L77) (private) | §3 |
| [`candidate`](../DFVS/Candidate.lean#L86-L90) | [cuts L247](cuts.tex#L247) |
| [`candidate_iff`](../DFVS/Candidate.lean#L92-L95) | §3 |
| [`candidate_spec`](../DFVS/Candidate.lean#L97-L102) | [cuts L487](cuts.tex#L487) |
| [`mem_candidate`](../DFVS/Candidate.lean#L105-L119) | [cuts L262](cuts.tex#L262), [guide L31](guide.tex#L31) |
| [`card_candidate`](../DFVS/Candidate.lean#L122-L140) | [algorithm L175](algorithm.tex#L175), [cuts L262](cuts.tex#L262), [guide L31](guide.tex#L31) |
| [`card_candidate_sharp`](../DFVS/Candidate.lean#L143-L153) | [algorithm L175](algorithm.tex#L175), [cuts L413](cuts.tex#L413), [guide L39](guide.tex#L39) |
| [`card_candidate_singleton`](../DFVS/Candidate.lean#L156-L171) | [cuts L463](cuts.tex#L463), [guide L41](guide.tex#L41) |

### [Pool](../DFVS/Pool.lean)

| Lean declaration | Companion |
|---|---|
| [`Cut.projectedSides`](../DFVS/Pool.lean#L21-L22) | §3 |
| [`Cut.projectedSides_card`](../DFVS/Pool.lean#L24-L25) | §3 |
| [`Cut.projectedSides_spec`](../DFVS/Pool.lean#L27-L31) | §3 |
| [`Cut.projectedSides_cover`](../DFVS/Pool.lean#L33-L38) | §3 |
| [`Cut.gateSides_eq_filter`](../DFVS/Pool.lean#L41-L56) | [cuts L233](cuts.tex#L233) |
| [`Cut.activeSides`](../DFVS/Pool.lean#L59-L60) | §3 |
| [`Cut.activeSides_eq`](../DFVS/Pool.lean#L62-L63) | [primitives L14](primitives.tex#L14) |
| [`Cut.seen`](../DFVS/Pool.lean#L65-L66) | [primitives L8](primitives.tex#L8) |
| [`Cut.seen_eq`](../DFVS/Pool.lean#L68-L69) | [primitives L12](primitives.tex#L12) |
| [`Cut.ahead`](../DFVS/Pool.lean#L71-L72) | [primitives L9](primitives.tex#L9) |
| [`Cut.ahead_eq`](../DFVS/Pool.lean#L74-L75) | [primitives L12](primitives.tex#L12) |
| [`Cut.activeFilter`](../DFVS/Pool.lean#L79-L83) | [algorithm L45](algorithm.tex#L45), [guide L105](guide.tex#L105) |
| [`Cut.activeFilter_eq`](../DFVS/Pool.lean#L85-L88) | [algorithm L46](algorithm.tex#L46), [primitives L13](primitives.tex#L13) |
| [`Cut.flowSides`](../DFVS/Pool.lean#L92-L93) | §3 |
| [`Cut.flowSides_eq`](../DFVS/Pool.lean#L95-L96) | §3 |
| [`Cut.flowSides_cost`](../DFVS/Pool.lean#L98-L100) | §3 |
| [`Cut.flowGateSides`](../DFVS/Pool.lean#L104-L106) | §3 |
| [`Cut.flowGateSides_eq`](../DFVS/Pool.lean#L108-L112) | [cuts L234](cuts.tex#L234), [primitives L13](primitives.tex#L13) |
| [`Cut.flowGateSides_card`](../DFVS/Pool.lean#L114-L116) | §3 |
| [`Cut.cutPool`](../DFVS/Pool.lean#L118-L119) | §3 |
| [`Cut.cutPool_card`](../DFVS/Pool.lean#L121-L122) | §3 |
| [`Cut.cutPool_sep`](../DFVS/Pool.lean#L124-L126) | §3 |
| [`Cut.region_eq`](../DFVS/Pool.lean#L128-L140) (private) | §3 |
| [`Cut.unique_dominator`](../DFVS/Pool.lean#L142-L150) (private) | §3 |
| [`fastCandidate`](../DFVS/Pool.lean#L156-L160) | [algorithm L65](algorithm.tex#L65), [cuts L247](cuts.tex#L247), [guide L105](guide.tex#L105) |
| [`fastCandidate_eq`](../DFVS/Pool.lean#L162-L164) | [algorithm L66](algorithm.tex#L66), [cuts L248](cuts.tex#L248), [guide L31](guide.tex#L31) |
| [`separators_eq_filter`](../DFVS/Pool.lean#L167-L188) | [cuts L203](cuts.tex#L203) |

### [Cut](../DFVS/Cut.lean)

| Lean declaration | Companion |
|---|---|
| [`Cut.erase_lower`](../DFVS/Cut.lean#L29-L35) (private) | §3 |
| [`Cut.erase_mark`](../DFVS/Cut.lean#L37-L39) | §3 |
| [`Cut.erase_vertex`](../DFVS/Cut.lean#L41-L43) | §3 |
| [`Cut.mark_farthest`](../DFVS/Cut.lean#L45-L52) | §3 |
| [`Cut.erase_farthest`](../DFVS/Cut.lean#L54-L61) | §3 |
| [`Cut.expand_cost`](../DFVS/Cut.lean#L63-L69) | [cuts L349](cuts.tex#L349) |
| [`Cut.force_cost`](../DFVS/Cut.lean#L71-L81) | [cuts L349](cuts.tex#L349) |
| [`Cut.weight`](../DFVS/Cut.lean#L83-L84) (private) | §3 |
| [`Cut.weight_mark`](../DFVS/Cut.lean#L86-L92) (private) | §3 |
| [`Cut.weight_force`](../DFVS/Cut.lean#L94-L107) (private) | §3 |
| [`Cut.weight_random`](../DFVS/Cut.lean#L109-L127) (private) | §3 |
| [`Cut.Valid.mk`](../DFVS/Cut.lean#L129-L129) (private) | §3 |
| [`Cut.Valid`](../DFVS/Cut.lean#L129-L134) (private) | §3 |
| [`Cut.Valid.casesOn`](../DFVS/Cut.lean#L129-L134) (private) | §3 |
| [`Cut.Valid.rec`](../DFVS/Cut.lean#L129-L134) (private) | §3 |
| [`Cut.Valid.recOn`](../DFVS/Cut.lean#L129-L134) (private) | §3 |
| [`Cut.Valid.size`](../DFVS/Cut.lean#L130-L130) (private) | §3 |
| [`Cut.Valid.marks`](../DFVS/Cut.lean#L131-L131) (private) | §3 |
| [`Cut.Valid.live`](../DFVS/Cut.lean#L132-L132) (private) | §3 |
| [`Cut.Valid.reach`](../DFVS/Cut.lean#L133-L133) (private) | §3 |
| [`Cut.Valid.budget`](../DFVS/Cut.lean#L134-L134) (private) | §3 |
| [`Cut.valid_mark`](../DFVS/Cut.lean#L136-L151) (private) | §3 |
| [`Cut.boundary_union`](../DFVS/Cut.lean#L153-L158) | §3 |
| [`Cut.valid_erase`](../DFVS/Cut.lean#L160-L169) (private) | §3 |
| [`Cut.valid_expand`](../DFVS/Cut.lean#L171-L177) (private) | §3 |
| [`Cut.mass`](../DFVS/Cut.lean#L179-L180) (private) | §3 |
| [`Cut.mass_mark`](../DFVS/Cut.lean#L182-L186) (private) | §3 |
| [`Cut.mass_branch`](../DFVS/Cut.lean#L188-L202) (private) | §3 |
| [`Cut.terminal`](../DFVS/Cut.lean#L204-L231) (private) | §3 |
| [`Cut.mass_bound`](../DFVS/Cut.lean#L235-L266) (private) | §3 |
| [`Cut.trace_bound`](../DFVS/Cut.lean#L271-L305) | [cuts L402](cuts.tex#L402), [guide L39](guide.tex#L39) |
| [`Cut.singleMass`](../DFVS/Cut.lean#L315-L316) (private) | §3 |
| [`Cut.single_branch`](../DFVS/Cut.lean#L318-L342) (private) | §3 |
| [`Cut.single_mark`](../DFVS/Cut.lean#L344-L351) (private) | §3 |
| [`Cut.single_mark_step`](../DFVS/Cut.lean#L353-L372) (private) | §3 |
| [`Cut.single_bound`](../DFVS/Cut.lean#L374-L424) (private) | §3 |
| [`Cut.single_trace_bound`](../DFVS/Cut.lean#L428-L466) | [cuts L463](cuts.tex#L463) |

### [Tree](../DFVS/Tree.lean)

| Lean declaration | Companion |
|---|---|
| [`card_candidate_log`](../DFVS/Tree.lean#L21-L24) | [branching L255](branching.tex#L255) |
| [`Tree.Node`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.casesOn`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.ctorElim`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.noConfusion`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.rec`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.recOn`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.root`](../DFVS/Tree.lean#L29-L29) | §3 |
| [`Tree.Node.root.elim`](../DFVS/Tree.lean#L29-L29) | §3 |
| [`Tree.Node.gate`](../DFVS/Tree.lean#L30-L30) | §3 |
| [`Tree.Node.gate.elim`](../DFVS/Tree.lean#L30-L30) | §3 |
| [`Tree.Node.gate.noConfusion`](../DFVS/Tree.lean#L30-L30) | §3 |
| [`Tree.Node.copy`](../DFVS/Tree.lean#L31-L31) | §3 |
| [`Tree.Node.copy.elim`](../DFVS/Tree.lean#L31-L31) | §3 |
| [`Tree.Node.copy.noConfusion`](../DFVS/Tree.lean#L31-L31) | §3 |
| [`Tree.instDecidableEqNode`](../DFVS/Tree.lean#L32-L32) | §3 |
| [`Tree.instDecidableEqNode.decEq`](../DFVS/Tree.lean#L32-L32) | §3 |
| [`Tree.instFintypeNode`](../DFVS/Tree.lean#L32-L32) | §3 |
| [`Tree.edge`](../DFVS/Tree.lean#L39-L43) | §3 |
| [`Tree.leaves`](../DFVS/Tree.lean#L45-L46) | §3 |
| [`Tree.prune`](../DFVS/Tree.lean#L48-L49) | §3 |
| [`Tree.card_leaves`](../DFVS/Tree.lean#L52-L57) | §3 |
| [`Tree.mem_leaves`](../DFVS/Tree.lean#L60-L61) | §3 |
| [`Tree.card_prune`](../DFVS/Tree.lean#L64-L68) | §3 |
| [`Tree.prune_protected`](../DFVS/Tree.lean#L71-L79) | §3 |
| [`Tree.mem_prune`](../DFVS/Tree.lean#L82-L82) | §3 |
| [`Tree.lift_pos`](../DFVS/Tree.lean#L85-L91) (private) | §3 |
| [`Tree.reach_copy`](../DFVS/Tree.lean#L93-L105) (private) | §3 |
| [`Tree.live`](../DFVS/Tree.lean#L107-L110) (private) | §3 |
| [`Tree.live_step`](../DFVS/Tree.lean#L112-L126) (private) | §3 |
| [`Tree.live_reach`](../DFVS/Tree.lean#L128-L138) (private) | §3 |
| [`Tree.isolate`](../DFVS/Tree.lean#L140-L156) | [cuts L481](cuts.tex#L481) |
| [`singleton_lower`](../DFVS/Tree.lean#L162-L181) | [cuts L482](cuts.tex#L482) |
| [`candidate_singleton_attained`](../DFVS/Tree.lean#L184-L199) | [cuts L488](cuts.tex#L488) |
| [`candidate_singleton_max`](../DFVS/Tree.lean#L202-L210) | [cuts L488](cuts.tex#L488), [guide L41](guide.tex#L41) |

## [4. Realizing a cut query by integral flow](flow.tex)

### [FlowBasic](../DFVS/FlowBasic.lean)

| Lean declaration | Companion |
|---|---|
| [`Flow.Network.mk`](../DFVS/FlowBasic.lean#L10-L10) | §4 |
| [`Flow.Network.mk.noConfusion`](../DFVS/FlowBasic.lean#L10-L10) | §4 |
| [`Flow.Network`](../DFVS/FlowBasic.lean#L10-L15) | [flow L7](flow.tex#L7) |
| [`Flow.Network.casesOn`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.noConfusion`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.rec`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.recOn`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.src`](../DFVS/FlowBasic.lean#L11-L11) | §4 |
| [`Flow.Network.dst`](../DFVS/FlowBasic.lean#L12-L12) | §4 |
| [`Flow.Network.tail`](../DFVS/FlowBasic.lean#L13-L13) | §4 |
| [`Flow.Network.head`](../DFVS/FlowBasic.lean#L14-L14) | §4 |
| [`Flow.Network.cap`](../DFVS/FlowBasic.lean#L15-L15) | §4 |
| [`Flow.Network.cut`](../DFVS/FlowBasic.lean#L19-L20) | §4 |
| [`Flow.Network.Side`](../DFVS/FlowBasic.lean#L22-L23) | §4 |

### [Path](../DFVS/Path.lean)

| Lean declaration | Companion |
|---|---|
| [`Flow.Network.Arc`](../DFVS/Path.lean#L20-L22) | §4 |
| [`Flow.Network.Can`](../DFVS/Path.lean#L24-L24) | §4 |
| [`Flow.Network.Move`](../DFVS/Path.lean#L29-L32) | §4 |
| [`Flow.Network.Path`](../DFVS/Path.lean#L35-L39) | [flow L28](flow.tex#L28) |
| [`Flow.Network.Path.casesOn`](../DFVS/Path.lean#L35-L39) | §4 |
| [`Flow.Network.Path.rec`](../DFVS/Path.lean#L35-L39) | §4 |
| [`Flow.Network.Path.recOn`](../DFVS/Path.lean#L35-L39) | §4 |
| [`Flow.Network.Path.start`](../DFVS/Path.lean#L37-L37) | §4 |
| [`Flow.Network.Path.extend`](../DFVS/Path.lean#L38-L39) | §4 |
| [`Flow.Network.Path.mem`](../DFVS/Path.lean#L41-L44) | §4 |
| [`Flow.Network.Path.initial`](../DFVS/Path.lean#L46-L55) | §4 |
| [`Flow.Network.Path.fresh`](../DFVS/Path.lean#L58-L70) | §4 |
| [`Flow.Network.Path.fresh_move`](../DFVS/Path.lean#L72-L79) (private) | §4 |
| [`Flow.Network.path_of_can`](../DFVS/Path.lean#L83-L91) | [flow L32](flow.tex#L32) |
| [`Flow.Network.remaining`](../DFVS/Path.lean#L93-L95) | §4 |
| [`Flow.Network.residual`](../DFVS/Path.lean#L99-L100) | §4 |
| [`Flow.Network.Move.bounded`](../DFVS/Path.lean#L103-L113) (private) | §4 |
| [`Flow.Network.Move.crossing`](../DFVS/Path.lean#L115-L130) (private) | §4 |
| [`Flow.Network.Path.invariant`](../DFVS/Path.lean#L132-L142) | [flow L43](flow.tex#L43) |
| [`Flow.Network.Feasible`](../DFVS/Path.lean#L145-L146) | [flow L15](flow.tex#L15) |
| [`Flow.Network.zero_feasible`](../DFVS/Path.lean#L151-L153) | §4 |
| [`Flow.Network.Feasible.augment`](../DFVS/Path.lean#L155-L162) | [flow L44](flow.tex#L44) |
| [`Flow.Network.Feasible.lower`](../DFVS/Path.lean#L165-L167) | §4 |

### [Augment](../DFVS/Augment.lean)

| Lean declaration | Companion |
|---|---|
| [`Flow.Network.Explore.Dart`](../DFVS/Augment.lean#L18-L18) | §4 |
| [`Flow.Network.Explore.origin`](../DFVS/Augment.lean#L20-L21) | §4 |
| [`Flow.Network.Explore.target`](../DFVS/Augment.lean#L23-L24) | §4 |
| [`Flow.Network.Explore.enabled`](../DFVS/Augment.lean#L26-L27) | §4 |
| [`Flow.Network.Explore.change`](../DFVS/Augment.lean#L29-L30) | §4 |
| [`Flow.Network.Explore.arc_iff`](../DFVS/Augment.lean#L33-L41) | §4 |
| [`Flow.Network.Explore.move`](../DFVS/Augment.lean#L44-L53) (private) | §4 |
| [`Flow.Network.Explore.State.mk`](../DFVS/Augment.lean#L55-L55) | §4 |
| [`Flow.Network.Explore.State.mk.noConfusion`](../DFVS/Augment.lean#L55-L55) | §4 |
| [`Flow.Network.Explore.State`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.casesOn`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.noConfusion`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.rec`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.recOn`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.seen`](../DFVS/Augment.lean#L56-L56) | §4 |
| [`Flow.Network.Explore.State.todo`](../DFVS/Augment.lean#L57-L57) | §4 |
| [`Flow.Network.Explore.State.flow`](../DFVS/Augment.lean#L58-L58) | §4 |
| [`Flow.Network.Explore.outgoing`](../DFVS/Augment.lean#L61-L61) | §4 |
| [`Flow.Network.Explore.start`](../DFVS/Augment.lean#L63-L64) | §4 |
| [`Flow.Network.Explore.instDecidableEnabled`](../DFVS/Augment.lean#L66-L68) | §4 |
| [`Flow.Network.Explore.inspect`](../DFVS/Augment.lean#L70-L74) | [augment L32](augment.tex#L32) |
| [`Flow.Network.Explore.Good.mk`](../DFVS/Augment.lean#L76-L76) | §4 |
| [`Flow.Network.Explore.Good`](../DFVS/Augment.lean#L76-L81) | [augment L41](augment.tex#L41) |
| [`Flow.Network.Explore.Good.casesOn`](../DFVS/Augment.lean#L76-L81) | §4 |
| [`Flow.Network.Explore.Good.rec`](../DFVS/Augment.lean#L76-L81) | §4 |
| [`Flow.Network.Explore.Good.recOn`](../DFVS/Augment.lean#L76-L81) | §4 |
| [`Flow.Network.Explore.Good.source`](../DFVS/Augment.lean#L77-L77) | §4 |
| [`Flow.Network.Explore.Good.can`](../DFVS/Augment.lean#L78-L78) | §4 |
| [`Flow.Network.Explore.Good.path`](../DFVS/Augment.lean#L79-L79) | §4 |
| [`Flow.Network.Explore.Good.origin_seen`](../DFVS/Augment.lean#L80-L80) | §4 |
| [`Flow.Network.Explore.Good.pending`](../DFVS/Augment.lean#L81-L81) | §4 |
| [`Flow.Network.Explore.start_good`](../DFVS/Augment.lean#L83-L93) | §4 |
| [`Flow.Network.Explore.Good.step`](../DFVS/Augment.lean#L97-L133) | [augment L58](augment.tex#L58) |
| [`Flow.Network.Explore.available`](../DFVS/Augment.lean#L137-L138) | §4 |
| [`Flow.Network.Explore.mem_available`](../DFVS/Augment.lean#L140-L141) | §4 |
| [`Flow.Network.Explore.Good.decrease`](../DFVS/Augment.lean#L143-L170) | [augment L67](augment.tex#L67) |
| [`Flow.Network.Explore.first`](../DFVS/Augment.lean#L173-L180) | §4 |
| [`Flow.Network.Explore.run`](../DFVS/Augment.lean#L182-L189) | §4 |
| [`Flow.Network.Explore.run_spec`](../DFVS/Augment.lean#L191-L210) | §4 |
| [`Flow.Network.Explore.Good.mem_iff`](../DFVS/Augment.lean#L213-L223) | §4 |
| [`Flow.Network.Explore.traverse`](../DFVS/Augment.lean#L225-L226) | §4 |
| [`Flow.Network.Explore.traverse_spec`](../DFVS/Augment.lean#L228-L235) | [augment L72](augment.tex#L72) |
| [`Flow.Network.augment`](../DFVS/Augment.lean#L241-L243) | [augment L4](augment.tex#L4) |
| [`Flow.Network.augment_none`](../DFVS/Augment.lean#L245-L247) | [augment L76](augment.tex#L76) |
| [`Flow.Network.augment_path`](../DFVS/Augment.lean#L249-L256) | [augment L76](augment.tex#L76) |
| [`Flow.Network.augment_visits`](../DFVS/Augment.lean#L258-L260) | [augment L79](augment.tex#L79) |

### [Flow](../DFVS/Flow.lean)

| Lean declaration | Companion |
|---|---|
| [`Flow.Network.closed_step`](../DFVS/Flow.lean#L23-L28) (private) | §4 |
| [`Flow.Network.reverse`](../DFVS/Flow.lean#L33-L34) | §4 |
| [`Flow.Network.reverse_can`](../DFVS/Flow.lean#L37-L43) | [flow L57](flow.tex#L57) |
| [`Flow.Network.far`](../DFVS/Flow.lean#L46-L47) | §4 |
| [`Flow.Network.mem_far`](../DFVS/Flow.lean#L49-L52) | [flow L59](flow.tex#L59) |
| [`Flow.Network.residual_far`](../DFVS/Flow.lean#L54-L70) (private) | §4 |
| [`Flow.Network.subset_far`](../DFVS/Flow.lean#L72-L77) (private) | §4 |
| [`Flow.Network.Answer`](../DFVS/Flow.lean#L80-L84) | §4 |
| [`Flow.Network.answer_far`](../DFVS/Flow.lean#L86-L98) (private) | §4 |
| [`Flow.Network.send`](../DFVS/Flow.lean#L101-L102) | §4 |
| [`Flow.Network.send_path`](../DFVS/Flow.lean#L105-L110) | §4 |
| [`Flow.Network.send_spec`](../DFVS/Flow.lean#L113-L116) | §4 |
| [`Flow.Network.decideCanSend`](../DFVS/Flow.lean#L119-L121) | §4 |
| [`Flow.Network.execute`](../DFVS/Flow.lean#L125-L130) | [flow L49](flow.tex#L49) |
| [`Flow.Network.execute_bound`](../DFVS/Flow.lean#L132-L140) (private) | §4 |
| [`Flow.Network.execute_spec`](../DFVS/Flow.lean#L142-L160) (private) | §4 |
| [`Flow.Network.query`](../DFVS/Flow.lean#L163-L164) | §4 |
| [`Flow.Network.calls`](../DFVS/Flow.lean#L166-L167) | §4 |
| [`Flow.Network.calls_le`](../DFVS/Flow.lean#L169-L170) | [flow L71](flow.tex#L71) |
| [`Flow.Network.query_spec`](../DFVS/Flow.lean#L172-L177) | [flow L70](flow.tex#L70) |

### [Network](../DFVS/Network.lean)

| Lean declaration | Companion |
|---|---|
| [`Cut.Net.Node`](../DFVS/Network.lean#L27-L27) | §4 |
| [`Cut.Net.source`](../DFVS/Network.lean#L29-L29) | §4 |
| [`Cut.Net.sink`](../DFVS/Network.lean#L30-L30) | §4 |
| [`Cut.Net.orig`](../DFVS/Network.lean#L31-L31) | §4 |
| [`Cut.Net.gate`](../DFVS/Network.lean#L32-L32) | §4 |
| [`Cut.Net.edges`](../DFVS/Network.lean#L34-L35) | §4 |
| [`Cut.Net.Edge`](../DFVS/Network.lean#L37-L37) | §4 |
| [`Cut.Net.wire`](../DFVS/Network.lean#L39-L46) | [flow L78](flow.tex#L78) |
| [`Cut.Net.network`](../DFVS/Network.lean#L48-L54) | §4 |
| [`Cut.Net.node_count`](../DFVS/Network.lean#L57-L59) | [flow L95](flow.tex#L95) |
| [`Cut.Net.edge_count`](../DFVS/Network.lean#L62-L64) | [flow L96](flow.tex#L96) |
| [`Cut.Net.capacities`](../DFVS/Network.lean#L66-L69) | §4 |
| [`Cut.Net.encode`](../DFVS/Network.lean#L71-L76) | §4 |
| [`Cut.Net.mem_source`](../DFVS/Network.lean#L79-L79) | §4 |
| [`Cut.Net.not_sink`](../DFVS/Network.lean#L82-L82) | §4 |
| [`Cut.Net.mem_orig`](../DFVS/Network.lean#L85-L86) | §4 |
| [`Cut.Net.mem_gate`](../DFVS/Network.lean#L89-L90) | §4 |
| [`Cut.Net.decode`](../DFVS/Network.lean#L92-L93) | §4 |
| [`Cut.Net.mem_decode`](../DFVS/Network.lean#L95-L96) | §4 |
| [`Cut.Net.decode_encode`](../DFVS/Network.lean#L98-L100) | §4 |
| [`Cut.Net.encode_side`](../DFVS/Network.lean#L102-L103) | §4 |
| [`Cut.Net.piece`](../DFVS/Network.lean#L105-L108) (private) | §4 |
| [`Cut.Net.split_cut`](../DFVS/Network.lean#L110-L117) (private) | §4 |
| [`Cut.Net.encode_cut`](../DFVS/Network.lean#L119-L157) | [flow L108](flow.tex#L108) |
| [`Cut.Net.forced`](../DFVS/Network.lean#L161-L170) (private) | §4 |
| [`Cut.Net.force_gate`](../DFVS/Network.lean#L172-L175) (private) | §4 |
| [`Cut.Net.decode_req`](../DFVS/Network.lean#L177-L193) | [flow L117](flow.tex#L117) |
| [`Cut.Net.sum_indicator_le`](../DFVS/Network.lean#L195-L204) (private) | §4 |
| [`Cut.Net.decode_le`](../DFVS/Network.lean#L206-L225) | [flow L117](flow.tex#L117) |
| [`Cut.Net.flowQuery`](../DFVS/Network.lean#L228-L229) | §4 |
| [`Cut.Net.flowQuery_eq`](../DFVS/Network.lean#L233-L261) | [flow L100](flow.tex#L100) |
| [`Cut.Net.flowQuery_spec`](../DFVS/Network.lean#L263-L265) | §4 |
| [`Cut.Net.search_eq`](../DFVS/Network.lean#L269-L273) | [algorithm L252](algorithm.tex#L252), [flow L125](flow.tex#L125) |
| [`Cut.Net.pathSearches`](../DFVS/Network.lean#L277-L288) | [flow L126](flow.tex#L126) |
| [`Cut.Net.pathSearches_le`](../DFVS/Network.lean#L290-L306) | [algorithm L252](algorithm.tex#L252) |
| [`Cut.Net.pathSearches_bound`](../DFVS/Network.lean#L308-L312) | [flow L130](flow.tex#L130) |

## [5. Graph traversals and cycle detection](primitives.tex)

### [ReachScan](../DFVS/ReachScan.lean)

| Lean declaration | Companion |
|---|---|
| [`Scan.State.mk`](../DFVS/ReachScan.lean#L12-L12) | §5 |
| [`Scan.State.mk.noConfusion`](../DFVS/ReachScan.lean#L12-L12) | §5 |
| [`Scan.State`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.casesOn`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.noConfusion`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.rec`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.recOn`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.seen`](../DFVS/ReachScan.lean#L13-L13) | §5 |
| [`Scan.State.todo`](../DFVS/ReachScan.lean#L14-L14) | §5 |
| [`Scan.done`](../DFVS/ReachScan.lean#L16-L16) | §5 |
| [`Scan.Valid`](../DFVS/ReachScan.lean#L18-L19) | §5 |
| [`Scan.offer`](../DFVS/ReachScan.lean#L21-L22) | §5 |
| [`Scan.push`](../DFVS/ReachScan.lean#L24-L28) | §5 |
| [`Scan.offer_spec`](../DFVS/ReachScan.lean#L32-L58) | §5 |
| [`Scan.push_spec`](../DFVS/ReachScan.lean#L60-L72) | [reachscan L45](reachscan.tex#L45) |
| [`Scan.edge`](../DFVS/ReachScan.lean#L74-L74) | §5 |
| [`Scan.step`](../DFVS/ReachScan.lean#L76-L77) | §5 |
| [`Scan.reached`](../DFVS/ReachScan.lean#L79-L80) | §5 |
| [`Scan.Inv.mk`](../DFVS/ReachScan.lean#L82-L82) | §5 |
| [`Scan.Inv`](../DFVS/ReachScan.lean#L82-L86) | [reachscan L49](reachscan.tex#L49) |
| [`Scan.Inv.casesOn`](../DFVS/ReachScan.lean#L82-L86) | §5 |
| [`Scan.Inv.rec`](../DFVS/ReachScan.lean#L82-L86) | §5 |
| [`Scan.Inv.recOn`](../DFVS/ReachScan.lean#L82-L86) | §5 |
| [`Scan.Inv.valid`](../DFVS/ReachScan.lean#L83-L83) | §5 |
| [`Scan.Inv.seeds`](../DFVS/ReachScan.lean#L84-L84) | §5 |
| [`Scan.Inv.sound`](../DFVS/ReachScan.lean#L85-L85) | §5 |
| [`Scan.Inv.closed`](../DFVS/ReachScan.lean#L86-L86) | §5 |
| [`Scan.initial`](../DFVS/ReachScan.lean#L90-L99) | §5 |
| [`Scan.reached.outside`](../DFVS/ReachScan.lean#L102-L106) | §5 |
| [`Scan.advance`](../DFVS/ReachScan.lean#L108-L137) | [reachscan L58](reachscan.tex#L58) |
| [`Scan.finish`](../DFVS/ReachScan.lean#L139-L145) | §5 |
| [`Scan.Result.mk`](../DFVS/ReachScan.lean#L147-L147) | §5 |
| [`Scan.Result.mk.noConfusion`](../DFVS/ReachScan.lean#L147-L147) | §5 |
| [`Scan.Result`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.casesOn`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.noConfusion`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.rec`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.recOn`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.seen`](../DFVS/ReachScan.lean#L148-L148) | §5 |
| [`Scan.Result.order`](../DFVS/ReachScan.lean#L149-L149) | §5 |
| [`Scan.Result.scans`](../DFVS/ReachScan.lean#L150-L150) | §5 |
| [`Scan.Result.setup`](../DFVS/ReachScan.lean#L151-L151) | §5 |
| [`Scan.visit`](../DFVS/ReachScan.lean#L153-L159) | §5 |
| [`Scan.Spec.mk`](../DFVS/ReachScan.lean#L161-L161) | §5 |
| [`Scan.Spec`](../DFVS/ReachScan.lean#L161-L167) | §5 |
| [`Scan.Spec.casesOn`](../DFVS/ReachScan.lean#L161-L167) | §5 |
| [`Scan.Spec.rec`](../DFVS/ReachScan.lean#L161-L167) | §5 |
| [`Scan.Spec.recOn`](../DFVS/ReachScan.lean#L161-L167) | §5 |
| [`Scan.Spec.correct`](../DFVS/ReachScan.lean#L163-L163) | §5 |
| [`Scan.Spec.unique`](../DFVS/ReachScan.lean#L164-L164) | §5 |
| [`Scan.Spec.fresh`](../DFVS/ReachScan.lean#L165-L165) | §5 |
| [`Scan.Spec.cover`](../DFVS/ReachScan.lean#L166-L166) | §5 |
| [`Scan.Spec.cost`](../DFVS/ReachScan.lean#L167-L167) | §5 |
| [`Scan.visit_spec`](../DFVS/ReachScan.lean#L171-L202) | [reachscan L70](reachscan.tex#L70) |
| [`Scan.entries`](../DFVS/ReachScan.lean#L204-L204) | §5 |
| [`Scan.Spec.scans_le`](../DFVS/ReachScan.lean#L206-L210) | §5 |
| [`Scan.run`](../DFVS/ReachScan.lean#L212-L215) | [reachscan L27](reachscan.tex#L27) |
| [`Scan.run_spec`](../DFVS/ReachScan.lean#L217-L222) | [reachscan L70](reachscan.tex#L70) |
| [`Scan.run_scans`](../DFVS/ReachScan.lean#L224-L226) | §5 |
| [`Scan.run_refl`](../DFVS/ReachScan.lean#L228-L232) | §5 |
| [`Scan.run_reach`](../DFVS/ReachScan.lean#L234-L250) | §5 |
| [`Scan.pushFirst`](../DFVS/ReachScan.lean#L254-L259) | §5 |
| [`Scan.first`](../DFVS/ReachScan.lean#L261-L262) | §5 |
| [`Scan.push_append`](../DFVS/ReachScan.lean#L265-L269) | §5 |
| [`Scan.pushFirst_spec`](../DFVS/ReachScan.lean#L272-L279) | [reachscan L85](reachscan.tex#L85) |
| [`Scan.pushFirst_cost`](../DFVS/ReachScan.lean#L282-L294) | [reachscan L87](reachscan.tex#L87) |
| [`Scan.positive`](../DFVS/ReachScan.lean#L296-L299) | [reachscan L76](reachscan.tex#L76) |
| [`Scan.positive_spec`](../DFVS/ReachScan.lean#L301-L306) | §5 |
| [`Scan.pos_head`](../DFVS/ReachScan.lean#L309-L315) | [reachscan L90](reachscan.tex#L90) |
| [`Scan.positive_front`](../DFVS/ReachScan.lean#L317-L327) | §5 |
| [`Scan.positive_cost`](../DFVS/ReachScan.lean#L329-L335) | §5 |
| [`Scan.Represents.mk`](../DFVS/ReachScan.lean#L339-L339) | §5 |
| [`Scan.Represents`](../DFVS/ReachScan.lean#L339-L341) | [reachscan L13](reachscan.tex#L13) |
| [`Scan.Represents.casesOn`](../DFVS/ReachScan.lean#L339-L341) | §5 |
| [`Scan.Represents.rec`](../DFVS/ReachScan.lean#L339-L341) | §5 |
| [`Scan.Represents.recOn`](../DFVS/ReachScan.lean#L339-L341) | §5 |
| [`Scan.Represents.exact_edge`](../DFVS/ReachScan.lean#L340-L340) | §5 |
| [`Scan.Represents.simple`](../DFVS/ReachScan.lean#L341-L341) | §5 |
| [`Scan.lists`](../DFVS/ReachScan.lean#L347-L348) | §5 |
| [`Scan.lists_represents`](../DFVS/ReachScan.lean#L351-L354) | §5 |
| [`Scan.Represents.entries_eq`](../DFVS/ReachScan.lean#L356-L367) | [reachscan L24](reachscan.tex#L24) |
| [`Scan.Represents.reach`](../DFVS/ReachScan.lean#L369-L374) | [reachscan L72](reachscan.tex#L72) |
| [`Scan.Represents.refl`](../DFVS/ReachScan.lean#L376-L378) | [reachscan L72](reachscan.tex#L72) |
| [`Scan.Represents.front`](../DFVS/ReachScan.lean#L380-L385) | [reachscan L92](reachscan.tex#L92) |
| [`Scan.build`](../DFVS/ReachScan.lean#L390-L394) | [reachscan L16](reachscan.tex#L16) |
| [`Scan.build_spec`](../DFVS/ReachScan.lean#L397-L417) | [reachscan L21](reachscan.tex#L21) |
| [`Scan.build_represents`](../DFVS/ReachScan.lean#L420-L424) | [reachscan L21](reachscan.tex#L21) |

### [SCC](../DFVS/SCC.lean)

| Lean declaration | Companion |
|---|---|
| [`SCC.State.mk`](../DFVS/SCC.lean#L24-L24) (private) | §5 |
| [`SCC.State.mk.noConfusion`](../DFVS/SCC.lean#L24-L24) (private) | §5 |
| [`SCC.State`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.casesOn`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.noConfusion`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.rec`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.recOn`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.seen`](../DFVS/SCC.lean#L25-L25) (private) | §5 |
| [`SCC.State.out`](../DFVS/SCC.lean#L26-L26) (private) | §5 |
| [`SCC.State.tag`](../DFVS/SCC.lean#L27-L27) (private) | §5 |
| [`SCC.State.tests`](../DFVS/SCC.lean#L28-L28) (private) | §5 |
| [`SCC.start`](../DFVS/SCC.lean#L30-L30) (private) | §5 |
| [`SCC.enter`](../DFVS/SCC.lean#L32-L33) (private) | §5 |
| [`SCC.leave`](../DFVS/SCC.lean#L35-L36) (private) | §5 |
| [`SCC.Ordered`](../DFVS/SCC.lean#L40-L44) (private) | §5 |
| [`SCC.Good.mk`](../DFVS/SCC.lean#L46-L46) (private) | §5 |
| [`SCC.Good`](../DFVS/SCC.lean#L46-L48) (private) | §5 |
| [`SCC.Good.casesOn`](../DFVS/SCC.lean#L46-L48) (private) | §5 |
| [`SCC.Good.rec`](../DFVS/SCC.lean#L46-L48) (private) | §5 |
| [`SCC.Good.recOn`](../DFVS/SCC.lean#L46-L48) (private) | §5 |
| [`SCC.Good.closed`](../DFVS/SCC.lean#L47-L47) (private) | §5 |
| [`SCC.Good.order`](../DFVS/SCC.lean#L48-L48) (private) | §5 |
| [`SCC.good_start`](../DFVS/SCC.lean#L50-L51) (private) | §5 |
| [`SCC.adj`](../DFVS/SCC.lean#L55-L55) (private) | §5 |
| [`SCC.mem_adj`](../DFVS/SCC.lean#L57-L58) (private) | §5 |
| [`SCC.visit`](../DFVS/SCC.lean#L62-L66) (private) | §5 |
| [`SCC.toll`](../DFVS/SCC.lean#L68-L69) (private) | §5 |
| [`SCC.Spec.mk`](../DFVS/SCC.lean#L71-L71) (private) | §5 |
| [`SCC.Spec`](../DFVS/SCC.lean#L71-L81) (private) | §5 |
| [`SCC.Spec.casesOn`](../DFVS/SCC.lean#L71-L81) (private) | §5 |
| [`SCC.Spec.rec`](../DFVS/SCC.lean#L71-L81) (private) | §5 |
| [`SCC.Spec.recOn`](../DFVS/SCC.lean#L71-L81) (private) | §5 |
| [`SCC.Spec.good`](../DFVS/SCC.lean#L73-L73) (private) | §5 |
| [`SCC.Spec.ext`](../DFVS/SCC.lean#L74-L74) (private) | §5 |
| [`SCC.Spec.all`](../DFVS/SCC.lean#L75-L75) (private) | §5 |
| [`SCC.Spec.out`](../DFVS/SCC.lean#L76-L76) (private) | §5 |
| [`SCC.Spec.path`](../DFVS/SCC.lean#L77-L77) (private) | §5 |
| [`SCC.Spec.old`](../DFVS/SCC.lean#L78-L78) (private) | §5 |
| [`SCC.Spec.fresh`](../DFVS/SCC.lean#L79-L79) (private) | §5 |
| [`SCC.Spec.len`](../DFVS/SCC.lean#L80-L80) (private) | §5 |
| [`SCC.Spec.bill`](../DFVS/SCC.lean#L81-L81) (private) | §5 |
| [`SCC.spec_cons`](../DFVS/SCC.lean#L85-L115) (private) | §5 |
| [`SCC.fold_spec`](../DFVS/SCC.lean#L117-L127) (private) | §5 |
| [`SCC.spec_skip`](../DFVS/SCC.lean#L129-L132) (private) | §5 |
| [`SCC.spec_leave`](../DFVS/SCC.lean#L137-L180) (private) | §5 |
| [`SCC.visit_spec`](../DFVS/SCC.lean#L182-L200) (private) | §5 |
| [`SCC.first`](../DFVS/SCC.lean#L204-L205) (private) | §5 |
| [`SCC.first_spec`](../DFVS/SCC.lean#L207-L218) (private) | §5 |
| [`SCC.sweep`](../DFVS/SCC.lean#L222-L224) (private) | §5 |
| [`SCC.Inv.mk`](../DFVS/SCC.lean#L226-L226) (private) | §5 |
| [`SCC.Inv`](../DFVS/SCC.lean#L226-L232) (private) | §5 |
| [`SCC.Inv.casesOn`](../DFVS/SCC.lean#L226-L232) (private) | §5 |
| [`SCC.Inv.rec`](../DFVS/SCC.lean#L226-L232) (private) | §5 |
| [`SCC.Inv.recOn`](../DFVS/SCC.lean#L226-L232) (private) | §5 |
| [`SCC.Inv.good`](../DFVS/SCC.lean#L227-L227) (private) | §5 |
| [`SCC.Inv.order`](../DFVS/SCC.lean#L228-L228) (private) | §5 |
| [`SCC.Inv.rest`](../DFVS/SCC.lean#L229-L229) (private) | §5 |
| [`SCC.Inv.small`](../DFVS/SCC.lean#L230-L230) (private) | §5 |
| [`SCC.Inv.edge`](../DFVS/SCC.lean#L231-L231) (private) | §5 |
| [`SCC.Inv.tied`](../DFVS/SCC.lean#L232-L232) (private) | §5 |
| [`SCC.back`](../DFVS/SCC.lean#L235-L244) (private) | §5 |
| [`SCC.advance`](../DFVS/SCC.lean#L248-L281) (private) | §5 |
| [`SCC.sweep_spec`](../DFVS/SCC.lean#L283-L296) (private) | §5 |
| [`SCC.second`](../DFVS/SCC.lean#L298-L298) (private) | §5 |
| [`SCC.second_spec`](../DFVS/SCC.lean#L300-L314) (private) | §5 |
| [`SCC.rank`](../DFVS/SCC.lean#L317-L317) | [scc L8](scc.tex#L8) |
| [`SCC.small`](../DFVS/SCC.lean#L319-L320) | [scc L74](scc.tex#L74) |
| [`SCC.anti`](../DFVS/SCC.lean#L322-L327) | [scc L74](scc.tex#L74) |
| [`SCC.tied`](../DFVS/SCC.lean#L329-L332) | [scc L74](scc.tex#L74) |
| [`SCC.visits`](../DFVS/SCC.lean#L335-L335) | §5 |
| [`SCC.visits_eq`](../DFVS/SCC.lean#L337-L344) | [scc L90](scc.tex#L90) |

### [Cycle](../DFVS/Cycle.lean)

| Lean declaration | Companion |
|---|---|
| [`Cycle.live`](../DFVS/Cycle.lean#L17-L18) | §5 |
| [`Cycle.edges`](../DFVS/Cycle.lean#L20-L21) | §5 |
| [`Cycle.live_count_le`](../DFVS/Cycle.lean#L23-L26) | §5 |
| [`Cycle.marks`](../DFVS/Cycle.lean#L28-L29) | §5 |
| [`Cycle.marks_spec`](../DFVS/Cycle.lean#L31-L51) | [primitives L27](primitives.tex#L27) |
| [`Cycle.cyclic`](../DFVS/Cycle.lean#L53-L54) | §5 |
| [`Cycle.mem_cyclic`](../DFVS/Cycle.lean#L56-L57) | [primitives L27](primitives.tex#L27) |
| [`Cycle.acyclic_iff`](../DFVS/Cycle.lean#L59-L60) | §5 |
| [`Cycle.decideFVS`](../DFVS/Cycle.lean#L63-L64) | [primitives L30](primitives.tex#L30) |
| [`Cycle.pivot`](../DFVS/Cycle.lean#L66-L69) | §5 |
| [`Cycle.pivot_spec`](../DFVS/Cycle.lean#L71-L73) | [primitives L32](primitives.tex#L32) |
| [`Cycle.visits`](../DFVS/Cycle.lean#L75-L76) | §5 |
| [`Cycle.visits_le`](../DFVS/Cycle.lean#L78-L84) | [primitives L35](primitives.tex#L35) |

## [6. Encoding and counting the branches](branching.tex)

### [Hierarchy](../DFVS/Hierarchy.lean)

| Lean declaration | Companion |
|---|---|
| [`tower`](../DFVS/Hierarchy.lean#L19-L21) | [branching L74](branching.tex#L74) |
| [`tower_zero`](../DFVS/Hierarchy.lean#L23-L23) | §6 |
| [`tower_succ`](../DFVS/Hierarchy.lean#L24-L24) | §6 |
| [`tower_strictMono`](../DFVS/Hierarchy.lean#L26-L27) | §6 |
| [`tower_ge`](../DFVS/Hierarchy.lean#L29-L33) | §6 |
| [`tower_pos`](../DFVS/Hierarchy.lean#L35-L36) | §6 |
| [`tower_dvd`](../DFVS/Hierarchy.lean#L38-L44) | §6 |
| [`period`](../DFVS/Hierarchy.lean#L46-L46) | [branching L75](branching.tex#L75) |
| [`period_zero`](../DFVS/Hierarchy.lean#L48-L48) | §6 |
| [`period_pos`](../DFVS/Hierarchy.lean#L49-L49) | §6 |
| [`tower_le_period`](../DFVS/Hierarchy.lean#L50-L50) | §6 |
| [`period_dvd`](../DFVS/Hierarchy.lean#L51-L51) | §6 |
| [`period_mono`](../DFVS/Hierarchy.lean#L52-L53) | §6 |
| [`period_succ`](../DFVS/Hierarchy.lean#L54-L55) | §6 |
| [`tower_exists`](../DFVS/Hierarchy.lean#L57-L58) (private) | §6 |
| [`logStar`](../DFVS/Hierarchy.lean#L60-L60) | [branching L74](branching.tex#L74) |
| [`le_tower_logStar`](../DFVS/Hierarchy.lean#L61-L61) | §6 |
| [`logStar_le`](../DFVS/Hierarchy.lean#L62-L62) | §6 |
| [`logStar_mono`](../DFVS/Hierarchy.lean#L63-L63) | §6 |
| [`logStar_succ`](../DFVS/Hierarchy.lean#L64-L65) | §6 |
| [`logStar_le_self`](../DFVS/Hierarchy.lean#L66-L67) | §6 |
| [`logStar_zero`](../DFVS/Hierarchy.lean#L68-L68) | §6 |
| [`logStar_one`](../DFVS/Hierarchy.lean#L69-L69) | §6 |
| [`period_exists`](../DFVS/Hierarchy.lean#L71-L72) (private) | §6 |
| [`levels`](../DFVS/Hierarchy.lean#L75-L75) | [branching L75](branching.tex#L75) |
| [`le_period_levels`](../DFVS/Hierarchy.lean#L76-L76) | §6 |
| [`levels_le`](../DFVS/Hierarchy.lean#L77-L77) | §6 |
| [`levels_le_logStar`](../DFVS/Hierarchy.lean#L78-L79) | §6 |
| [`levels_pos`](../DFVS/Hierarchy.lean#L80-L84) | §6 |
| [`starts`](../DFVS/Hierarchy.lean#L91-L92) | [branching L96](branching.tex#L96) |
| [`mem_starts`](../DFVS/Hierarchy.lean#L94-L96) | §6 |
| [`one_mem_starts`](../DFVS/Hierarchy.lean#L98-L99) | §6 |
| [`starts_root`](../DFVS/Hierarchy.lean#L101-L104) | §6 |
| [`starts_zero`](../DFVS/Hierarchy.lean#L106-L112) | §6 |
| [`starts_nested`](../DFVS/Hierarchy.lean#L114-L118) | [branching L115](branching.tex#L115) |
| [`nextStarts`](../DFVS/Hierarchy.lean#L120-L121) (private) | §6 |
| [`stop`](../DFVS/Hierarchy.lean#L124-L125) | [branching L96](branching.tex#L96) |
| [`next_spec`](../DFVS/Hierarchy.lean#L127-L137) (private) | §6 |
| [`stop_bounds`](../DFVS/Hierarchy.lean#L139-L145) | §6 |
| [`stop_lt`](../DFVS/Hierarchy.lean#L147-L152) | §6 |
| [`stop_root`](../DFVS/Hierarchy.lean#L154-L157) | §6 |
| [`stop_zero`](../DFVS/Hierarchy.lean#L159-L165) | §6 |
| [`next_residue`](../DFVS/Hierarchy.lean#L167-L174) (private) | §6 |
| [`stop_length`](../DFVS/Hierarchy.lean#L176-L187) | [branching L114](branching.tex#L114) |
| [`interval_unique`](../DFVS/Hierarchy.lean#L189-L212) | [branching L108](branching.tex#L108) |
| [`interval_nested`](../DFVS/Hierarchy.lean#L214-L219) | [branching L115](branching.tex#L115) |
| [`anchor`](../DFVS/Hierarchy.lean#L225-L226) | §6 |
| [`levelD`](../DFVS/Hierarchy.lean#L229-L230) | §6 |
| [`levelS`](../DFVS/Hierarchy.lean#L233-L234) | §6 |
| [`interval_sum`](../DFVS/Hierarchy.lean#L236-L253) | §6 |
| [`sum_levelD`](../DFVS/Hierarchy.lean#L255-L257) | §6 |
| [`sum_levelS`](../DFVS/Hierarchy.lean#L259-L261) | §6 |
| [`levelS_pos`](../DFVS/Hierarchy.lean#L263-L270) | [branching L197](branching.tex#L197) |
| [`anchor_zero`](../DFVS/Hierarchy.lean#L272-L274) | §6 |
| [`anchor_antitone`](../DFVS/Hierarchy.lean#L276-L284) | §6 |
| [`sum_div_tower`](../DFVS/Hierarchy.lean#L287-L297) | [branching L154](branching.tex#L154) |
| [`sum_mod_period`](../DFVS/Hierarchy.lean#L300-L311) (private) | §6 |
| [`anchor_average`](../DFVS/Hierarchy.lean#L313-L320) | [branching L162](branching.tex#L162) |
| [`offsetCount`](../DFVS/Hierarchy.lean#L322-L322) | §6 |
| [`offsetCount_pos`](../DFVS/Hierarchy.lean#L324-L324) | §6 |
| [`offsetCount_lt`](../DFVS/Hierarchy.lean#L325-L329) | §6 |
| [`anchorCost`](../DFVS/Hierarchy.lean#L331-L332) | §6 |
| [`offset_exists`](../DFVS/Hierarchy.lean#L334-L337) (private) | §6 |
| [`offset`](../DFVS/Hierarchy.lean#L340-L340) | [branching L137](branching.tex#L137) |
| [`offset_lt`](../DFVS/Hierarchy.lean#L342-L343) | §6 |
| [`anchorCost_le`](../DFVS/Hierarchy.lean#L345-L371) | [branching L171](branching.tex#L171) |
| [`sum_anchor_le`](../DFVS/Hierarchy.lean#L373-L376) | [branching L172](branching.tex#L172) |

### [Branching](../DFVS/Branching.lean)

| Lean declaration | Companion |
|---|---|
| [`block_growth`](../DFVS/Branching.lean#L16-L31) (private) | §6 |
| [`weighted_growth`](../DFVS/Branching.lean#L33-L42) (private) | §6 |
| [`twice_le_two_pow`](../DFVS/Branching.lean#L44-L49) (private) | §6 |
| [`choose_weighted_aux`](../DFVS/Branching.lean#L52-L68) | [branching L238](branching.tex#L238) |
| [`choose_weighted_le`](../DFVS/Branching.lean#L70-L72) | §6 |
| [`sharp_log_factor`](../DFVS/Branching.lean#L76-L97) | [branching L255](branching.tex#L255) |
| [`sharp_factor_le`](../DFVS/Branching.lean#L100-L111) | [branching L246](branching.tex#L246) |
| [`nestedProduct`](../DFVS/Branching.lean#L114-L115) | §6 |
| [`nestedProduct_le`](../DFVS/Branching.lean#L117-L123) | §6 |
| [`intervalFactor`](../DFVS/Branching.lean#L127-L129) | §6 |
| [`branchProduct`](../DFVS/Branching.lean#L132-L134) | §6 |
| [`selected_count_le`](../DFVS/Branching.lean#L138-L160) | [branching L286](branching.tex#L286) |
| [`partition_le`](../DFVS/Branching.lean#L163-L166) | §6 |
| [`sum_div_le`](../DFVS/Branching.lean#L168-L174) (private) | §6 |
| [`intervalFactor_le`](../DFVS/Branching.lean#L180-L199) (private) | §6 |
| [`level_product_le`](../DFVS/Branching.lean#L201-L213) (private) | §6 |
| [`branchProduct_le`](../DFVS/Branching.lean#L215-L234) | [branching L334](branching.tex#L334) |
| [`total_branching_le`](../DFVS/Branching.lean#L237-L246) | §6 |
| [`coarse_branching_le`](../DFVS/Branching.lean#L249-L261) | §6 |
| [`sharp_branching_le`](../DFVS/Branching.lean#L264-L274) | §6 |

### [Profile](../DFVS/Profile.lean)

| Lean declaration | Companion |
|---|---|
| [`Profile.mk`](../DFVS/Profile.lean#L14-L14) | §6 |
| [`Profile.mk.noConfusion`](../DFVS/Profile.lean#L14-L14) | §6 |
| [`Profile`](../DFVS/Profile.lean#L14-L22) | [branching L29](branching.tex#L29) |
| [`Profile.casesOn`](../DFVS/Profile.lean#L14-L22) | §6 |
| [`Profile.noConfusion`](../DFVS/Profile.lean#L14-L22) | §6 |
| [`Profile.rec`](../DFVS/Profile.lean#L14-L22) | §6 |
| [`Profile.recOn`](../DFVS/Profile.lean#L14-L22) | §6 |
| [`Profile.H`](../DFVS/Profile.lean#L15-L15) | §6 |
| [`Profile.w`](../DFVS/Profile.lean#L16-L16) | §6 |
| [`Profile.z`](../DFVS/Profile.lean#L17-L17) | §6 |
| [`Profile.ht`](../DFVS/Profile.lean#L18-L18) | §6 |
| [`Profile.pos`](../DFVS/Profile.lean#L19-L19) | §6 |
| [`Profile.sw`](../DFVS/Profile.lean#L20-L20) | §6 |
| [`Profile.sz`](../DFVS/Profile.lean#L21-L21) | §6 |
| [`Profile.pad`](../DFVS/Profile.lean#L22-L22) | §6 |
| [`upto_succ`](../DFVS/Profile.lean#L26-L32) | §6 |
| [`Profile.bars`](../DFVS/Profile.lean#L36-L36) | §6 |
| [`Profile.bars_strict`](../DFVS/Profile.lean#L38-L47) (private) | §6 |
| [`Profile.bars_card`](../DFVS/Profile.lean#L49-L54) (private) | §6 |
| [`Profile.bars_inj`](../DFVS/Profile.lean#L56-L72) (private) | §6 |
| [`Profile.bars_sub`](../DFVS/Profile.lean#L74-L81) (private) | §6 |
| [`Profile.code`](../DFVS/Profile.lean#L83-L89) | [branching L48](branching.tex#L48) |
| [`Profile.code_inj`](../DFVS/Profile.lean#L91-L109) | §6 |
| [`Profile.instFintype`](../DFVS/Profile.lean#L111-L111) | §6 |
| [`Profile.card_le`](../DFVS/Profile.lean#L113-L117) | [branching L49](branching.tex#L49) |
| [`Profile.r`](../DFVS/Profile.lean#L119-L119) | §6 |
| [`Sweep.width`](../DFVS/Profile.lean#L127-L127) | §6 |
| [`Sweep.deletedSize`](../DFVS/Profile.lean#L129-L130) | §6 |
| [`Sweep.deletion_sum`](../DFVS/Profile.lean#L132-L143) | [branching L63](branching.tex#L63) |
| [`Sweep.width_sum`](../DFVS/Profile.lean#L145-L148) | [branching L63](branching.tex#L63) |
| [`Sweep.profile`](../DFVS/Profile.lean#L151-L168) | [branching L64](branching.tex#L64) |
| [`Sweep.sparse`](../DFVS/Profile.lean#L171-L171) | §6 |
| [`Sweep.sparse_zero`](../DFVS/Profile.lean#L173-L174) | §6 |
| [`Sweep.sparse_anti`](../DFVS/Profile.lean#L176-L181) | [branching L187](branching.tex#L187) |
| [`Sweep.sparse_count`](../DFVS/Profile.lean#L183-L191) | [branching L188](branching.tex#L188) |
| [`Sweep.sparse_card`](../DFVS/Profile.lean#L193-L199) | [branching L188](branching.tex#L188) |

### [Choices](../DFVS/Choices.lean)

| Lean declaration | Companion |
|---|---|
| [`cap`](../DFVS/Choices.lean#L14-L14) | [branching L201](branching.tex#L201) |
| [`Profile.count`](../DFVS/Choices.lean#L20-L20) | §6 |
| [`Profile.sizeAt`](../DFVS/Choices.lean#L21-L21) | §6 |
| [`Profile.budgetAt`](../DFVS/Choices.lean#L22-L22) | §6 |
| [`Profile.optionsAt`](../DFVS/Choices.lean#L23-L23) | §6 |
| [`Profile.Masks`](../DFVS/Choices.lean#L25-L25) | §6 |
| [`Profile.Cuts`](../DFVS/Choices.lean#L26-L26) | §6 |
| [`Profile.Split`](../DFVS/Choices.lean#L27-L28) | §6 |
| [`Profile.Plan`](../DFVS/Choices.lean#L29-L29) | §6 |
| [`Profile.Ticket`](../DFVS/Choices.lean#L30-L30) | [branching L261](branching.tex#L261) |
| [`Profile.masks_card`](../DFVS/Choices.lean#L32-L39) | §6 |
| [`Profile.split_card`](../DFVS/Choices.lean#L41-L45) | §6 |
| [`Profile.ticket_card`](../DFVS/Choices.lean#L47-L63) | [branching L291](branching.tex#L291) |
| [`Profile.ticket_bound`](../DFVS/Choices.lean#L65-L68) | §6 |
| [`Profile.ticket_coarse`](../DFVS/Choices.lean#L70-L73) | §6 |
| [`Branch`](../DFVS/Choices.lean#L77-L77) | [algorithm L3](algorithm.tex#L3), [branching L300](branching.tex#L300) |
| [`branch_card_le`](../DFVS/Choices.lean#L79-L89) | [branching L338](branching.tex#L338) |
| [`branches_sharp`](../DFVS/Choices.lean#L91-L93) | [branching L341](branching.tex#L341) |
| [`branches_coarse`](../DFVS/Choices.lean#L95-L97) | [branching L341](branching.tex#L341), [conclusion L86](conclusion.tex#L86) |
| [`orderOf`](../DFVS/Choices.lean#L100-L101) | [algorithm L14](algorithm.tex#L14) |
| [`pick`](../DFVS/Choices.lean#L103-L104) | §6 |
| [`pick_exists`](../DFVS/Choices.lean#L106-L112) | [algorithm L21](algorithm.tex#L21) |
| [`part`](../DFVS/Choices.lean#L116-L120) | [algorithm L72](algorithm.tex#L72) |
| [`part_exists`](../DFVS/Choices.lean#L122-L137) | [algorithm L77](algorithm.tex#L77) |

## [7. Disjoint compression by interval traversal](algorithm.tex)

### [Traversal](../DFVS/Traversal.lean)

| Lean declaration | Companion |
|---|---|
| [`locate`](../DFVS/Traversal.lean#L13-L14) | [algorithm L86](algorithm.tex#L86) |
| [`locate_spec`](../DFVS/Traversal.lean#L16-L20) | §7 |
| [`walk`](../DFVS/Traversal.lean#L22-L28) | [algorithm L87](algorithm.tex#L87) |
| [`walk_correct`](../DFVS/Traversal.lean#L30-L58) | [algorithm L106](algorithm.tex#L106) |
| [`Profile.masks`](../DFVS/Traversal.lean#L64-L69) | [algorithm L23](algorithm.tex#L23) |
| [`Profile.St`](../DFVS/Traversal.lean#L71-L71) | §7 |
| [`Profile.leaf`](../DFVS/Traversal.lean#L75-L80) | [algorithm L48](algorithm.tex#L48) |
| [`Sweep.state`](../DFVS/Traversal.lean#L88-L88) | §7 |
| [`Sweep.masks_exist`](../DFVS/Traversal.lean#L90-L110) | [algorithm L151](algorithm.tex#L151) |
| [`Sweep.cuts_exist`](../DFVS/Traversal.lean#L112-L134) | [algorithm L160](algorithm.tex#L160) |

### [Algorithm](../DFVS/Algorithm.lean)

| Lean declaration | Companion |
|---|---|
| [`Profile.select`](../DFVS/Algorithm.lean#L21-L25) | [algorithm L65](algorithm.tex#L65) |
| [`Profile.solve`](../DFVS/Algorithm.lean#L27-L37) | [algorithm L31](algorithm.tex#L31), [guide L33](guide.tex#L33) |
| [`Profile.run`](../DFVS/Algorithm.lean#L39-L40) | [algorithm L109](algorithm.tex#L109), [algorithm L340](algorithm.tex#L340) |
| [`Sweep.Needed`](../DFVS/Algorithm.lean#L47-L47) | [algorithm L133](algorithm.tex#L133) |
| [`Sweep.GoodSplit`](../DFVS/Algorithm.lean#L49-L54) | §7 |
| [`Sweep.split_exists`](../DFVS/Algorithm.lean#L56-L116) | [algorithm L187](algorithm.tex#L187) |
| [`Sweep.Faithful.mk`](../DFVS/Algorithm.lean#L118-L118) | §7 |
| [`Sweep.Faithful`](../DFVS/Algorithm.lean#L118-L122) | [algorithm L191](algorithm.tex#L191) |
| [`Sweep.Faithful.casesOn`](../DFVS/Algorithm.lean#L118-L122) | §7 |
| [`Sweep.Faithful.rec`](../DFVS/Algorithm.lean#L118-L122) | §7 |
| [`Sweep.Faithful.recOn`](../DFVS/Algorithm.lean#L118-L122) | §7 |
| [`Sweep.Faithful.masks`](../DFVS/Algorithm.lean#L119-L119) | §7 |
| [`Sweep.Faithful.cuts`](../DFVS/Algorithm.lean#L120-L120) | §7 |
| [`Sweep.Faithful.splits`](../DFVS/Algorithm.lean#L122-L122) | §7 |
| [`Sweep.faithful_exists`](../DFVS/Algorithm.lean#L124-L128) | [algorithm L192](algorithm.tex#L192) |
| [`Sweep.solve_correct`](../DFVS/Algorithm.lean#L131-L149) | [algorithm L207](algorithm.tex#L207) |
| [`Sweep.run_correct`](../DFVS/Algorithm.lean#L151-L174) | [algorithm L212](algorithm.tex#L212), [guide L33](guide.tex#L33) |
| [`output`](../DFVS/Algorithm.lean#L178-L179) | §7 |
| [`accept`](../DFVS/Algorithm.lean#L181-L182) | [algorithm L111](algorithm.tex#L111) |
| [`decideAccept`](../DFVS/Algorithm.lean#L185-L188) | [primitives L30](primitives.tex#L30) |
| [`results`](../DFVS/Algorithm.lean#L190-L192) | [algorithm L218](algorithm.tex#L218) |
| [`results_sound`](../DFVS/Algorithm.lean#L194-L197) | [algorithm L219](algorithm.tex#L219) |
| [`results_complete`](../DFVS/Algorithm.lean#L199-L205) | [algorithm L220](algorithm.tex#L220) |
| [`disjointSolver`](../DFVS/Algorithm.lean#L209-L211) | [algorithm L118](algorithm.tex#L118), [algorithm L353](algorithm.tex#L353) |
| [`disjoint_correct`](../DFVS/Algorithm.lean#L213-L227) | [algorithm L221](algorithm.tex#L221), [conclusion L39](conclusion.tex#L39), [guide L33](guide.tex#L33) |

### [Meter](../DFVS/Meter.lean)

| Lean declaration | Companion |
|---|---|
| [`walk_meter`](../DFVS/Meter.lean#L13-L47) | [algorithm L320](algorithm.tex#L320) |
| [`Profile.Cost`](../DFVS/Meter.lean#L53-L53) | §7 |
| [`Profile.metered`](../DFVS/Meter.lean#L55-L65) | [algorithm L323](algorithm.tex#L323) |
| [`Profile.Bounded`](../DFVS/Meter.lean#L67-L68) | §7 |
| [`Profile.metered_spec`](../DFVS/Meter.lean#L70-L95) | [algorithm L328](algorithm.tex#L328) |

### [Accounting](../DFVS/Accounting.lean)

| Lean declaration | Companion |
|---|---|
| [`scans`](../DFVS/Accounting.lean#L17-L19) | [algorithm L234](algorithm.tex#L234) |
| [`scans_le`](../DFVS/Accounting.lean#L21-L52) | [algorithm L278](algorithm.tex#L278) |
| [`Profile.allowance`](../DFVS/Accounting.lean#L57-L57) | [algorithm L296](algorithm.tex#L296) |
| [`Profile.tariff`](../DFVS/Accounting.lean#L61-L68) | [algorithm L281](algorithm.tex#L281) |
| [`Profile.tariff_le`](../DFVS/Accounting.lean#L70-L95) | [algorithm L295](algorithm.tex#L295) |
| [`Profile.execute`](../DFVS/Accounting.lean#L99-L101) | [algorithm L331](algorithm.tex#L331), [guide L104](guide.tex#L104) |
| [`Profile.execute_spec`](../DFVS/Accounting.lean#L103-L125) | [algorithm L339](algorithm.tex#L339), [compression L163](compression.tex#L163) |
| [`totalWork`](../DFVS/Accounting.lean#L129-L130) | [algorithm L357](algorithm.tex#L357), [compression L150](compression.tex#L150) |
| [`totalWork_le`](../DFVS/Accounting.lean#L132-L148) | [algorithm L366](algorithm.tex#L366), [guide L35](guide.tex#L35) |

### [Visits](../DFVS/Visits.lean)

| Lean declaration | Companion |
|---|---|
| [`cutVisits`](../DFVS/Visits.lean#L11-L18) | [algorithm L256](algorithm.tex#L256) |
| [`cutVisits_le`](../DFVS/Visits.lean#L20-L45) | [algorithm L262](algorithm.tex#L262) |
| [`family_inputs`](../DFVS/Visits.lean#L47-L62) | [algorithm L247](algorithm.tex#L247) |

## [8. Minimum compression and transfer to arc deletion](compression.tex)

### [Compression](../DFVS/Compression.lean)

| Lean declaration | Companion |
|---|---|
| [`Compression.remove`](../DFVS/Compression.lean#L19-L20) | §8 |
| [`Compression.pos_remove`](../DFVS/Compression.lean#L26-L37) | §8 |
| [`Compression.fvs_remove`](../DFVS/Compression.lean#L39-L40) | [compression L23](compression.tex#L23) |
| [`Compression.reduced_known`](../DFVS/Compression.lean#L42-L44) | [compression L48](compression.tex#L48) |
| [`Compression.intersection_iff`](../DFVS/Compression.lean#L47-L63) | [compression L49](compression.tex#L49) |
| [`Compression.loop_forced`](../DFVS/Compression.lean#L66-L68) | [conclusion L101](conclusion.tex#L101) |
| [`Compression.preprocess`](../DFVS/Compression.lean#L70-L81) | [compression L28](compression.tex#L28) |
| [`Compression.Run.mk`](../DFVS/Compression.lean#L86-L86) | §8 |
| [`Compression.Run.mk.noConfusion`](../DFVS/Compression.lean#L86-L86) | §8 |
| [`Compression.Run`](../DFVS/Compression.lean#L86-L88) | [main L121](main.tex#L121) |
| [`Compression.Run.casesOn`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.noConfusion`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.rec`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.recOn`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.out`](../DFVS/Compression.lean#L87-L87) | §8 |
| [`Compression.Run.work`](../DFVS/Compression.lean#L88-L88) | §8 |
| [`Compression.Solver`](../DFVS/Compression.lean#L90-L90) | §8 |
| [`Compression.DisjointCorrect`](../DFVS/Compression.lean#L93-L96) | §8 |
| [`Compression.Correct`](../DFVS/Compression.lean#L98-L100) | §8 |
| [`Compression.Minimum`](../DFVS/Compression.lean#L102-L103) | §8 |
| [`Compression.first`](../DFVS/Compression.lean#L106-L114) (private) | §8 |
| [`Compression.first_some`](../DFVS/Compression.lean#L116-L127) (private) | §8 |
| [`Compression.first_none`](../DFVS/Compression.lean#L129-L140) (private) | §8 |
| [`Compression.first_bound`](../DFVS/Compression.lean#L142-L149) (private) | §8 |
| [`Compression.guesses`](../DFVS/Compression.lean#L156-L157) | §8 |
| [`Compression.guesses_length`](../DFVS/Compression.lean#L159-L160) | §8 |
| [`Compression.mem_guesses`](../DFVS/Compression.lean#L162-L172) | §8 |
| [`Compression.branch`](../DFVS/Compression.lean#L176-L181) | §8 |
| [`Compression.compress`](../DFVS/Compression.lean#L183-L184) | [compression L52](compression.tex#L52) |
| [`Compression.compress_bound`](../DFVS/Compression.lean#L186-L194) | §8 |
| [`Compression.compress_correct`](../DFVS/Compression.lean#L196-L225) | [compression L60](compression.tex#L60) |
| [`Compression.restore`](../DFVS/Compression.lean#L229-L232) (private) | §8 |
| [`Compression.restore_correct`](../DFVS/Compression.lean#L234-L246) (private) | §8 |
| [`Compression.restore_bound`](../DFVS/Compression.lean#L248-L254) (private) | §8 |
| [`Compression.insertAll`](../DFVS/Compression.lean#L258-L266) | §8 |
| [`Compression.insertAll_correct`](../DFVS/Compression.lean#L268-L289) | [compression L86](compression.tex#L86) |
| [`Compression.insertAll_bound`](../DFVS/Compression.lean#L293-L308) | [compression L87](compression.tex#L87) |
| [`Compression.least`](../DFVS/Compression.lean#L311-L320) | §8 |
| [`Compression.least_correct`](../DFVS/Compression.lean#L324-L342) | [compression L94](compression.tex#L94) |
| [`Compression.least_bound`](../DFVS/Compression.lean#L344-L359) | §8 |
| [`Compression.minimum`](../DFVS/Compression.lean#L363-L365) | §8 |
| [`Compression.minimum_correct`](../DFVS/Compression.lean#L367-L380) | [compression L95](compression.tex#L95) |
| [`Compression.minimum_bound`](../DFVS/Compression.lean#L382-L389) | §8 |
| [`Compression.solve_all`](../DFVS/Compression.lean#L393-L395) | §8 |

### [Lift](../DFVS/Lift.lean)

| Lean declaration | Companion |
|---|---|
| [`steps`](../DFVS/Lift.lean#L18-L19) | §8 |
| [`steps_le`](../DFVS/Lift.lean#L21-L33) | §8 |
| [`steps_exp_le`](../DFVS/Lift.lean#L35-L37) | §8 |
| [`disjointTime`](../DFVS/Lift.lean#L40-L41) | [compression L101](compression.tex#L101) |
| [`branch_time_le`](../DFVS/Lift.lean#L45-L52) | [compression L121](compression.tex#L121) |
| [`psi`](../DFVS/Lift.lean#L55-L56) | [compression L101](compression.tex#L101), [conclusion L14](conclusion.tex#L14) |
| [`psi_ge`](../DFVS/Lift.lean#L58-L61) | §8 |
| [`psi_doubles`](../DFVS/Lift.lean#L63-L70) | §8 |
| [`compression_time_le`](../DFVS/Lift.lean#L73-L85) | [compression L139](compression.tex#L139) |
| [`psi_sum`](../DFVS/Lift.lean#L88-L95) | [compression L139](compression.tex#L139) |
| [`arbitrary_compression_time_le`](../DFVS/Lift.lean#L97-L100) | §8 |
| [`fullTime`](../DFVS/Lift.lean#L103-L104) | [compression L101](compression.tex#L101) |
| [`lrs_time_le`](../DFVS/Lift.lean#L107-L114) | [compression L239](compression.tex#L239), [conclusion L57](conclusion.tex#L57) |
| [`arc_size_le`](../DFVS/Lift.lean#L116-L121) | §8 |
| [`arc_time_le`](../DFVS/Lift.lean#L125-L133) | [compression L303](compression.tex#L303) |
| [`coarse_time_asymptotic`](../DFVS/Lift.lean#L136-L149) | [conclusion L89](conclusion.tex#L89) |

### [Reduction](../DFVS/Reduction.lean)

| Lean declaration | Companion |
|---|---|
| [`Compression.arcCount`](../DFVS/Reduction.lean#L17-L18) | §8 |
| [`Compression.charge`](../DFVS/Reduction.lean#L22-L22) | §8 |
| [`Compression.charge_dominates`](../DFVS/Reduction.lean#L24-L30) | [compression L112](compression.tex#L112) |
| [`Compression.weighted_sum_le`](../DFVS/Reduction.lean#L32-L39) | §8 |
| [`Compression.KnownOracle`](../DFVS/Reduction.lean#L41-L42) | §8 |
| [`Compression.oracle`](../DFVS/Reduction.lean#L48-L50) | §8 |
| [`Compression.KnownBound`](../DFVS/Reduction.lean#L54-L56) | §8 |
| [`Compression.oracle_bound`](../DFVS/Reduction.lean#L58-L63) | [compression L140](compression.tex#L140), [conclusion L39](conclusion.tex#L39) |
| [`Compression.direct`](../DFVS/Reduction.lean#L67-L72) | [compression L235](compression.tex#L235) |
| [`Compression.ArcCorrect`](../DFVS/Reduction.lean#L74-L76) | §8 |
| [`Compression.projectRun`](../DFVS/Reduction.lean#L82-L83) | §8 |
| [`Compression.project_correct`](../DFVS/Reduction.lean#L86-L96) | §8 |

### [Measured](../DFVS/Measured.lean)

| Lean declaration | Companion |
|---|---|
| [`Compression.trial`](../DFVS/Measured.lean#L20-L28) (private) | §8 |
| [`Compression.compress_eq`](../DFVS/Measured.lean#L30-L39) (private) | §8 |
| [`Compression.Tracks.mk`](../DFVS/Measured.lean#L41-L41) (private) | §8 |
| [`Compression.Tracks`](../DFVS/Measured.lean#L41-L44) (private) | §8 |
| [`Compression.Tracks.casesOn`](../DFVS/Measured.lean#L41-L44) (private) | §8 |
| [`Compression.Tracks.rec`](../DFVS/Measured.lean#L41-L44) (private) | §8 |
| [`Compression.Tracks.recOn`](../DFVS/Measured.lean#L41-L44) (private) | §8 |
| [`Compression.Tracks.out`](../DFVS/Measured.lean#L42-L42) (private) | §8 |
| [`Compression.Tracks.work`](../DFVS/Measured.lean#L43-L43) (private) | §8 |
| [`Compression.Tracks.budget`](../DFVS/Measured.lean#L44-L44) (private) | §8 |
| [`Compression.trial_tracks`](../DFVS/Measured.lean#L46-L61) (private) | §8 |
| [`Compression.trial_head`](../DFVS/Measured.lean#L63-L75) (private) | §8 |
| [`Compression.arcCount_remove_le`](../DFVS/Measured.lean#L79-L83) | §8 |
| [`Compression.measuredCall`](../DFVS/Measured.lean#L90-L96) | [algorithm L344](algorithm.tex#L344), [compression L150](compression.tex#L150), [guide L103](guide.tex#L103) |
| [`Compression.measuredCall_out`](../DFVS/Measured.lean#L98-L104) | [algorithm L354](algorithm.tex#L354) |
| [`Compression.measuredCall_le`](../DFVS/Measured.lean#L106-L108) | §8 |
| [`Compression.measuredCall_budget`](../DFVS/Measured.lean#L110-L114) (private) | §8 |
| [`Compression.call_slack`](../DFVS/Measured.lean#L117-L135) (private) | §8 |
| [`Compression.guesses_head`](../DFVS/Measured.lean#L143-L154) (private) | §8 |
| [`Compression.measuredBranch`](../DFVS/Measured.lean#L158-L165) | §8 |
| [`Compression.reserve`](../DFVS/Measured.lean#L167-L167) (private) | §8 |
| [`Compression.reserve_le`](../DFVS/Measured.lean#L169-L178) (private) | §8 |
| [`Compression.branch_tracks`](../DFVS/Measured.lean#L180-L214) (private) | §8 |
| [`Compression.measuredCompress`](../DFVS/Measured.lean#L216-L217) | §8 |
| [`Compression.compress_tracks`](../DFVS/Measured.lean#L219-L236) (private) | §8 |
| [`Compression.measuredRestore`](../DFVS/Measured.lean#L240-L245) | §8 |
| [`Compression.measuredInsert`](../DFVS/Measured.lean#L247-L255) | §8 |
| [`Compression.keep`](../DFVS/Measured.lean#L260-L262) (private) | §8 |
| [`Compression.debt`](../DFVS/Measured.lean#L264-L266) (private) | §8 |
| [`Compression.debt_le`](../DFVS/Measured.lean#L269-L270) (private) | §8 |
| [`Compression.debt_step`](../DFVS/Measured.lean#L273-L277) (private) | §8 |
| [`Compression.keep_step`](../DFVS/Measured.lean#L280-L286) (private) | §8 |
| [`Compression.keep_le`](../DFVS/Measured.lean#L289-L293) (private) | §8 |
| [`Compression.plainRestore`](../DFVS/Measured.lean#L295-L297) (private) | §8 |
| [`Compression.restore_step`](../DFVS/Measured.lean#L299-L329) (private) | §8 |
| [`Compression.insert_tracks`](../DFVS/Measured.lean#L331-L351) (private) | §8 |
| [`Compression.measuredLeast`](../DFVS/Measured.lean#L356-L366) | §8 |
| [`Compression.carry`](../DFVS/Measured.lean#L368-L370) (private) | §8 |
| [`Compression.least_tracks`](../DFVS/Measured.lean#L372-L413) (private) | §8 |
| [`Compression.measuredOracle`](../DFVS/Measured.lean#L418-L422) | [compression L146](compression.tex#L146), [guide L101](guide.tex#L101) |
| [`Compression.measuredOracle_spec`](../DFVS/Measured.lean#L426-L439) | [compression L227](compression.tex#L227), [conclusion L73](conclusion.tex#L73) |
| [`Compression.measuredOracle_bound`](../DFVS/Measured.lean#L441-L449) | [compression L229](compression.tex#L229) |

### [Arcs](../DFVS/Arcs.lean)

| Lean declaration | Companion |
|---|---|
| [`Arcs.Node`](../DFVS/Arcs.lean#L18-L18) | §8 |
| [`Arcs.remaining`](../DFVS/Arcs.lean#L20-L21) | §8 |
| [`Arcs.FAS`](../DFVS/Arcs.lean#L23-L23) | §8 |
| [`Arcs.subdivide`](../DFVS/Arcs.lean#L25-L28) | §8 |
| [`Arcs.orig`](../DFVS/Arcs.lean#L30-L32) (private) | §8 |
| [`Arcs.project_walk`](../DFVS/Arcs.lean#L38-L77) (private) | §8 |
| [`Arcs.toFVS`](../DFVS/Arcs.lean#L79-L84) | §8 |
| [`Arcs.lift`](../DFVS/Arcs.lean#L88-L88) | §8 |
| [`Arcs.lift_fvs`](../DFVS/Arcs.lean#L90-L92) | [compression L275](compression.tex#L275) |
| [`Arcs.lift_card`](../DFVS/Arcs.lean#L94-L95) | §8 |
| [`Arcs.survivor`](../DFVS/Arcs.lean#L98-L109) | [compression L279](compression.tex#L279) |
| [`Arcs.project`](../DFVS/Arcs.lean#L113-L114) | §8 |
| [`Arcs.mem_project`](../DFVS/Arcs.lean#L116-L117) | §8 |
| [`Arcs.project_card`](../DFVS/Arcs.lean#L119-L124) | §8 |
| [`Arcs.lift_walk`](../DFVS/Arcs.lean#L126-L138) (private) | §8 |
| [`Arcs.toFAS`](../DFVS/Arcs.lean#L140-L143) | [compression L284](compression.tex#L284) |
| [`Arcs.reduction`](../DFVS/Arcs.lean#L146-L153) | [compression L284](compression.tex#L284), [guide L37](guide.tex#L37) |
| [`Arcs.vertex_count`](../DFVS/Arcs.lean#L158-L160) | [compression L297](compression.tex#L297) |
| [`Arcs.arc_count`](../DFVS/Arcs.lean#L166-L188) | [compression L297](compression.tex#L297) |

## [9. A decomposition for recursive compression](recursive.tex)

### [Recursive](../DFVS/Recursive.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.Graph.mk`](../DFVS/Recursive.lean#L23-L23) | §9 |
| [`Recursive.Graph.mk.noConfusion`](../DFVS/Recursive.lean#L23-L23) | §9 |
| [`Recursive.Graph`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.casesOn`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.noConfusion`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.rec`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.recOn`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.V`](../DFVS/Recursive.lean#L24-L24) | §9 |
| [`Recursive.Graph.fin`](../DFVS/Recursive.lean#L25-L25) | §9 |
| [`Recursive.Graph.G`](../DFVS/Recursive.lean#L26-L26) | §9 |
| [`Recursive.Graph.size`](../DFVS/Recursive.lean#L31-L31) | §9 |
| [`Recursive.Graph.induce`](../DFVS/Recursive.lean#L33-L34) | §9 |
| [`Recursive.Graph.Yes`](../DFVS/Recursive.lean#L36-L36) | §9 |
| [`Recursive.project`](../DFVS/Recursive.lean#L40-L41) | §9 |
| [`Recursive.promote`](../DFVS/Recursive.lean#L43-L44) | §9 |
| [`Recursive.project_sub`](../DFVS/Recursive.lean#L46-L49) | §9 |
| [`Recursive.promote_sub`](../DFVS/Recursive.lean#L51-L54) | §9 |
| [`Recursive.promote_card`](../DFVS/Recursive.lean#L56-L57) | §9 |
| [`Recursive.project_card`](../DFVS/Recursive.lean#L59-L60) | §9 |
| [`Recursive.project_solution`](../DFVS/Recursive.lean#L62-L69) | [recursive L26](recursive.tex#L26) |
| [`Recursive.promoted_solution`](../DFVS/Recursive.lean#L71-L73) | §9 |
| [`Recursive.Blocks`](../DFVS/Recursive.lean#L76-L78) | [recursive L18](recursive.tex#L18) |
| [`Recursive.local_walk`](../DFVS/Recursive.lean#L80-L92) (private) | §9 |
| [`Recursive.combine`](../DFVS/Recursive.lean#L94-L107) | [recursive L25](recursive.tex#L25) |
| [`Recursive.restrict_remove`](../DFVS/Recursive.lean#L109-L114) (private) | §9 |
| [`Recursive.strict_budget`](../DFVS/Recursive.lean#L116-L125) (private) | §9 |
| [`Recursive.localArcs`](../DFVS/Recursive.lean#L127-L128) (private) | §9 |
| [`Recursive.subarcs`](../DFVS/Recursive.lean#L130-L136) (private) | §9 |
| [`Recursive.child_size`](../DFVS/Recursive.lean#L138-L154) | [recursive L16](recursive.tex#L16) |
| [`Recursive.Plan.mk`](../DFVS/Recursive.lean#L156-L156) | §9 |
| [`Recursive.Plan.mk.noConfusion`](../DFVS/Recursive.lean#L156-L156) | §9 |
| [`Recursive.Plan`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.casesOn`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.noConfusion`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.rec`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.recOn`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.S`](../DFVS/Recursive.lean#L157-L157) | §9 |
| [`Recursive.Plan.A`](../DFVS/Recursive.lean#L158-L158) | §9 |
| [`Recursive.Plan.B`](../DFVS/Recursive.lean#L159-L159) | §9 |
| [`Recursive.Plan.budget`](../DFVS/Recursive.lean#L160-L160) | §9 |
| [`Recursive.Plan.left`](../DFVS/Recursive.lean#L162-L162) | §9 |
| [`Recursive.Plan.right`](../DFVS/Recursive.lean#L163-L163) | §9 |
| [`Recursive.Good`](../DFVS/Recursive.lean#L169-L174) | [recursive L29](recursive.tex#L29) |
| [`Recursive.children_yes`](../DFVS/Recursive.lean#L176-L190) | [conclusion L30](conclusion.tex#L30), [recursive L40](recursive.tex#L40) |
| [`Recursive.Split`](../DFVS/Recursive.lean#L194-L194) | §9 |
| [`Recursive.Structural`](../DFVS/Recursive.lean#L196-L198) | §9 |
| [`Recursive.unit`](../DFVS/Recursive.lean#L200-L200) | [conclusion L14](conclusion.tex#L14) |
| [`Recursive.fee`](../DFVS/Recursive.lean#L201-L201) | [conclusion L14](conclusion.tex#L14) |
| [`Recursive.fee_le`](../DFVS/Recursive.lean#L203-L210) (private) | §9 |
| [`Recursive.child_cost`](../DFVS/Recursive.lean#L214-L226) | [conclusion L23](conclusion.tex#L23) |
| [`Recursive.merge`](../DFVS/Recursive.lean#L228-L233) | [conclusion L26](conclusion.tex#L26) |
| [`Recursive.impossible`](../DFVS/Recursive.lean#L235-L238) (private) | §9 |
| [`Recursive.merge_spec`](../DFVS/Recursive.lean#L240-L286) | [conclusion L41](conclusion.tex#L41) |
| [`Recursive.search`](../DFVS/Recursive.lean#L288-L299) | §9 |
| [`Recursive.search_spec`](../DFVS/Recursive.lean#L301-L341) | [conclusion L55](conclusion.tex#L55) |
| [`Recursive.solve`](../DFVS/Recursive.lean#L343-L344) | §9 |
| [`Recursive.solve_spec`](../DFVS/Recursive.lean#L346-L363) | [conclusion L61](conclusion.tex#L61) |
| [`Recursive.dfvs`](../DFVS/Recursive.lean#L365-L369) | §9 |
| [`Recursive.dfas`](../DFVS/Recursive.lean#L371-L379) | §9 |

### [Blocks](../DFVS/Blocks.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.induce_mono`](../DFVS/Blocks.lean#L22-L34) | §9 |
| [`Recursive.induce_empty`](../DFVS/Blocks.lean#L36-L43) | §9 |
| [`Recursive.induce_univ`](../DFVS/Blocks.lean#L45-L58) | §9 |
| [`Recursive.confined`](../DFVS/Blocks.lean#L61-L69) | §9 |
| [`Recursive.cyclic_induce`](../DFVS/Blocks.lean#L73-L86) | §9 |
| [`Recursive.Blocks.skip`](../DFVS/Blocks.lean#L88-L98) | §9 |
| [`Recursive.case_outer`](../DFVS/Blocks.lean#L100-L110) (private) | §9 |
| [`Recursive.Blocks.swap`](../DFVS/Blocks.lean#L112-L113) | §9 |
| [`Recursive.Blocks.cut`](../DFVS/Blocks.lean#L116-L137) | [recursive L156](recursive.tex#L156) |
| [`Recursive.Blocks.inter`](../DFVS/Blocks.lean#L139-L145) | §9 |
| [`Recursive.regionPlan`](../DFVS/Blocks.lean#L149-L159) | §9 |
| [`Recursive.regionPlan_spec`](../DFVS/Blocks.lean#L161-L195) | [recursive L169](recursive.tex#L169) |
| [`Recursive.region_cases`](../DFVS/Blocks.lean#L197-L206) | §9 |

### [RootCut](../DFVS/RootCut.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.Allowed`](../DFVS/RootCut.lean#L14-L15) | §9 |
| [`Recursive.allowed_iff`](../DFVS/RootCut.lean#L17-L32) | [recursive L54](recursive.tex#L54) |
| [`Recursive.root_cut_pos`](../DFVS/RootCut.lean#L34-L44) | §9 |
| [`Recursive.solution_cut`](../DFVS/RootCut.lean#L46-L57) | [recursive L67](recursive.tex#L67) |
| [`Recursive.shrink`](../DFVS/RootCut.lean#L59-L60) | §9 |
| [`Recursive.shrink_good`](../DFVS/RootCut.lean#L62-L78) | [recursive L67](recursive.tex#L67) |
| [`Recursive.rootQuery`](../DFVS/RootCut.lean#L80-L81) | §9 |
| [`Recursive.rootQuery_spec`](../DFVS/RootCut.lean#L83-L92) | [recursive L68](recursive.tex#L68) |

### [Median](../DFVS/Median.lean)

| Lean declaration | Companion |
|---|---|
| [`Median.Optimal`](../DFVS/Median.lean#L18-L19) | §9 |
| [`Median.Junction.mk`](../DFVS/Median.lean#L22-L22) | §9 |
| [`Median.Junction`](../DFVS/Median.lean#L22-L27) | [recursive L72](recursive.tex#L72) |
| [`Median.Junction.casesOn`](../DFVS/Median.lean#L22-L27) | §9 |
| [`Median.Junction.rec`](../DFVS/Median.lean#L22-L27) | §9 |
| [`Median.Junction.recOn`](../DFVS/Median.lean#L22-L27) | §9 |
| [`Median.Junction.sub`](../DFVS/Median.lean#L24-L24) | §9 |
| [`Median.Junction.light`](../DFVS/Median.lean#L25-L25) | §9 |
| [`Median.Junction.heavy`](../DFVS/Median.lean#L26-L26) | §9 |
| [`Median.Junction.adjacent`](../DFVS/Median.lean#L27-L27) | §9 |
| [`Median.uncross`](../DFVS/Median.lean#L29-L50) | [recursive L92](recursive.tex#L92) |
| [`Median.raise_lower`](../DFVS/Median.lean#L55-L68) (private) | §9 |
| [`Median.lower_upper`](../DFVS/Median.lean#L73-L100) (private) | §9 |
| [`Median.Junction.bounds`](../DFVS/Median.lean#L105-L135) | [recursive L106](recursive.tex#L106) |
| [`Median.least_card`](../DFVS/Median.lean#L138-L145) (private) | §9 |
| [`Median.greatest_card`](../DFVS/Median.lean#L148-L155) (private) | §9 |
| [`Median.junction_exists`](../DFVS/Median.lean#L158-L176) | [recursive L80](recursive.tex#L80) |
| [`Median.median`](../DFVS/Median.lean#L178-L188) | §9 |

### [Pivot](../DFVS/Pivot.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.mass`](../DFVS/Pivot.lean#L18-L18) | §9 |
| [`Recursive.Selector`](../DFVS/Pivot.lean#L20-L20) | §9 |
| [`Recursive.Balanced`](../DFVS/Pivot.lean#L22-L27) | §9 |
| [`Recursive.gap`](../DFVS/Pivot.lean#L29-L30) | §9 |
| [`Recursive.extend`](../DFVS/Pivot.lean#L32-L33) | §9 |
| [`Recursive.Stage.mk`](../DFVS/Pivot.lean#L35-L35) | §9 |
| [`Recursive.Stage`](../DFVS/Pivot.lean#L35-L39) | [recursive L174](recursive.tex#L174) |
| [`Recursive.Stage.casesOn`](../DFVS/Pivot.lean#L35-L39) | §9 |
| [`Recursive.Stage.rec`](../DFVS/Pivot.lean#L35-L39) | §9 |
| [`Recursive.Stage.recOn`](../DFVS/Pivot.lean#L35-L39) | §9 |
| [`Recursive.Stage.root`](../DFVS/Pivot.lean#L36-L36) | §9 |
| [`Recursive.Stage.blocks`](../DFVS/Pivot.lean#L37-L37) | §9 |
| [`Recursive.Stage.size`](../DFVS/Pivot.lean#L38-L38) | §9 |
| [`Recursive.Stage.progress`](../DFVS/Pivot.lean#L39-L39) | §9 |
| [`Recursive.start_stage`](../DFVS/Pivot.lean#L41-L47) | [recursive L183](recursive.tex#L183) |
| [`Recursive.next_stage`](../DFVS/Pivot.lean#L49-L73) | [recursive L184](recursive.tex#L184) |

### [Decompose](../DFVS/Decompose.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.finiteSelector`](../DFVS/Decompose.lean#L18-L22) | §9 |
| [`Recursive.finite_balanced`](../DFVS/Decompose.lean#L24-L27) | [recursive L81](recursive.tex#L81) |
| [`Recursive.descend`](../DFVS/Decompose.lean#L30-L44) | §9 |
| [`Recursive.descend_spec`](../DFVS/Decompose.lean#L46-L93) | [recursive L184](recursive.tex#L184) |
| [`Recursive.splitWith`](../DFVS/Decompose.lean#L97-L101) | §9 |
| [`Recursive.split_structural`](../DFVS/Decompose.lean#L103-L127) | [guide L21](guide.tex#L21), [recursive L185](recursive.tex#L185) |
| [`Recursive.split_rounds`](../DFVS/Decompose.lean#L131-L135) | §9 |

### [Chain](../DFVS/Chain.lean)

| Lean declaration | Companion |
|---|---|
| [`Flow.Network.Numbering.mk`](../DFVS/Chain.lean#L24-L24) | §9 |
| [`Flow.Network.Numbering.mk.noConfusion`](../DFVS/Chain.lean#L24-L24) | §9 |
| [`Flow.Network.Numbering`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.casesOn`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.noConfusion`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.rec`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.recOn`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.rank`](../DFVS/Chain.lean#L25-L25) | §9 |
| [`Flow.Network.Numbering.small`](../DFVS/Chain.lean#L26-L26) | §9 |
| [`Flow.Network.Numbering.anti`](../DFVS/Chain.lean#L27-L27) | §9 |
| [`Flow.Network.Numbering.tied`](../DFVS/Chain.lean#L28-L28) | §9 |
| [`Flow.Network.numbering`](../DFVS/Chain.lean#L33-L37) | §9 |
| [`Flow.Network.numbering_visits`](../DFVS/Chain.lean#L40-L54) | [recursive L123](recursive.tex#L123) |
| [`Flow.Network.Numbering.side`](../DFVS/Chain.lean#L56-L57) | §9 |
| [`Flow.Network.Numbering.mem_side`](../DFVS/Chain.lean#L59-L61) | §9 |
| [`Flow.Network.Numbering.side_src`](../DFVS/Chain.lean#L63-L65) | §9 |
| [`Flow.Network.Numbering.side_closed`](../DFVS/Chain.lean#L67-L71) | §9 |
| [`Flow.Network.Numbering.side_mono`](../DFVS/Chain.lean#L73-L76) | §9 |
| [`Flow.Network.Numbering.side_jump`](../DFVS/Chain.lean#L78-L83) | §9 |
| [`Flow.Network.minimum_closed`](../DFVS/Chain.lean#L87-L96) | [recursive L115](recursive.tex#L115) |
| [`Flow.Network.Numbering.minimum`](../DFVS/Chain.lean#L98-L114) | §9 |
| [`Flow.Network.Numbering.extremes`](../DFVS/Chain.lean#L116-L123) | §9 |
| [`Flow.Network.lastFlow`](../DFVS/Chain.lean#L128-L130) | §9 |
| [`Flow.Network.lastFlow_eq`](../DFVS/Chain.lean#L132-L142) | §9 |
| [`Flow.Network.lastFlow_spec`](../DFVS/Chain.lean#L145-L162) | [recursive L115](recursive.tex#L115) |

### [Select](../DFVS/Select.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.rootNet`](../DFVS/Select.lean#L18-L19) | §9 |
| [`Recursive.finalFlow`](../DFVS/Select.lean#L21-L22) | §9 |
| [`Recursive.Order`](../DFVS/Select.lean#L24-L25) | §9 |
| [`Recursive.Order.layer`](../DFVS/Select.lean#L27-L27) | §9 |
| [`Recursive.encoded`](../DFVS/Select.lean#L29-L33) | §9 |
| [`Recursive.decoded`](../DFVS/Select.lean#L35-L40) | §9 |
| [`Recursive.Order.Optimality.mk`](../DFVS/Select.lean#L42-L42) | §9 |
| [`Recursive.Order.Optimality`](../DFVS/Select.lean#L42-L47) | §9 |
| [`Recursive.Order.Optimality.casesOn`](../DFVS/Select.lean#L42-L47) | §9 |
| [`Recursive.Order.Optimality.rec`](../DFVS/Select.lean#L42-L47) | §9 |
| [`Recursive.Order.Optimality.recOn`](../DFVS/Select.lean#L42-L47) | §9 |
| [`Recursive.Order.Optimality.opt`](../DFVS/Select.lean#L43-L43) | §9 |
| [`Recursive.Order.Optimality.extreme`](../DFVS/Select.lean#L44-L44) | §9 |
| [`Recursive.Order.Optimality.adj`](../DFVS/Select.lean#L46-L46) | §9 |
| [`Recursive.Order.ordered`](../DFVS/Select.lean#L49-L51) | §9 |
| [`Recursive.Order.optimality`](../DFVS/Select.lean#L53-L86) | [recursive L116](recursive.tex#L116) |
| [`Recursive.Order.entry`](../DFVS/Select.lean#L88-L92) | §9 |
| [`Recursive.Order.entry_spec`](../DFVS/Select.lean#L94-L105) | §9 |
| [`Recursive.Order.events`](../DFVS/Select.lean#L109-L111) | §9 |
| [`Recursive.Order.events_length`](../DFVS/Select.lean#L113-L115) | §9 |
| [`Recursive.count_filter`](../DFVS/Select.lean#L117-L124) (private) | §9 |
| [`Recursive.Order.events_count`](../DFVS/Select.lean#L126-L147) | [recursive L150](recursive.tex#L150) |
| [`Recursive.histogram`](../DFVS/Select.lean#L150-L152) | §9 |
| [`Recursive.histogram_spec`](../DFVS/Select.lean#L154-L160) | [recursive L151](recursive.tex#L151) |
| [`Recursive.cumulative`](../DFVS/Select.lean#L162-L163) | §9 |
| [`Recursive.cumulative_spec`](../DFVS/Select.lean#L165-L178) | §9 |
| [`Recursive.scan`](../DFVS/Select.lean#L181-L186) | §9 |
| [`Recursive.scan_spec`](../DFVS/Select.lean#L188-L206) | [recursive L151](recursive.tex#L151) |
| [`Recursive.Order.fromTables`](../DFVS/Select.lean#L209-L214) | §9 |
| [`Recursive.Order.fromTables_eq`](../DFVS/Select.lean#L216-L219) | §9 |
| [`Recursive.Order.pick`](../DFVS/Select.lean#L221-L227) | §9 |
| [`Recursive.Order.pick_spec`](../DFVS/Select.lean#L229-L253) | [recursive L152](recursive.tex#L152) |
| [`Recursive.Labeler`](../DFVS/Select.lean#L256-L256) | §9 |
| [`Recursive.selectWith`](../DFVS/Select.lean#L258-L259) | §9 |
| [`Recursive.balancedWith`](../DFVS/Select.lean#L261-L264) | §9 |
| [`Recursive.residualSelect`](../DFVS/Select.lean#L266-L267) | §9 |
| [`Recursive.residualBalanced`](../DFVS/Select.lean#L269-L269) | [recursive L152](recursive.tex#L152) |

### [SelectionCost](../DFVS/SelectionCost.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.rootQuery_final`](../DFVS/SelectionCost.lean#L22-L31) | [recursive L189](recursive.tex#L189) |
| [`Recursive.srcTable`](../DFVS/SelectionCost.lean#L34-L36) | §9 |
| [`Recursive.entry_lookup`](../DFVS/SelectionCost.lean#L38-L44) | §9 |
| [`Recursive.selectionVisits`](../DFVS/SelectionCost.lean#L49-L53) | §9 |
| [`Recursive.selectionVisits_le`](../DFVS/SelectionCost.lean#L55-L73) | [recursive L204](recursive.tex#L204) |

### [SplitCost](../DFVS/SplitCost.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.residualOrder`](../DFVS/SplitCost.lean#L22-L23) | §9 |
| [`Recursive.residualOrder_eq`](../DFVS/SplitCost.lean#L25-L26) | §9 |
| [`Recursive.regionVisits`](../DFVS/SplitCost.lean#L31-L38) | §9 |
| [`Recursive.regionVisits_le`](../DFVS/SplitCost.lean#L40-L53) | §9 |
| [`Recursive.failedVisits`](../DFVS/SplitCost.lean#L57-L59) | §9 |
| [`Recursive.stageVisits`](../DFVS/SplitCost.lean#L61-L62) | §9 |
| [`Recursive.failedVisits_le`](../DFVS/SplitCost.lean#L64-L71) | §9 |
| [`Recursive.stageVisits_le`](../DFVS/SplitCost.lean#L73-L80) | [recursive L204](recursive.tex#L204) |
| [`Recursive.networkSize_le`](../DFVS/SplitCost.lean#L82-L87) | §9 |
| [`Recursive.retainedRoot`](../DFVS/SplitCost.lean#L89-L92) | §9 |
| [`Recursive.retainedRoot_eq`](../DFVS/SplitCost.lean#L94-L95) | §9 |
| [`Recursive.meteredDescend`](../DFVS/SplitCost.lean#L97-L112) | §9 |
| [`Recursive.meteredDescend_spec`](../DFVS/SplitCost.lean#L114-L139) | [recursive L205](recursive.tex#L205) |
| [`Recursive.meteredSplit`](../DFVS/SplitCost.lean#L142-L148) | [guide L99](guide.tex#L99) |
| [`Recursive.splitCost`](../DFVS/SplitCost.lean#L150-L150) | §9 |
| [`Recursive.meteredSplit_out`](../DFVS/SplitCost.lean#L152-L161) | [recursive L205](recursive.tex#L205) |
| [`Recursive.splitCost_le`](../DFVS/SplitCost.lean#L163-L187) | [recursive L206](recursive.tex#L206) |
| [`Recursive.meteredSplit_spec`](../DFVS/SplitCost.lean#L189-L191) | [conclusion L67](conclusion.tex#L67) |

## [10. Solving the recurrence](conclusion.tex)

### [Full](../DFVS/Full.lean)

| Lean declaration | Companion |
|---|---|
| [`Recursive.Tracks`](../DFVS/Full.lean#L15-L15) | [conclusion L64](conclusion.tex#L64) |
| [`Recursive.recombine`](../DFVS/Full.lean#L17-L22) | [guide L100](guide.tex#L100) |
| [`Recursive.recombine_tracks`](../DFVS/Full.lean#L24-L36) | [conclusion L74](conclusion.tex#L74) |
| [`Recursive.measuredSearch`](../DFVS/Full.lean#L38-L50) | [guide L98](guide.tex#L98) |
| [`Recursive.measuredSearch_tracks`](../DFVS/Full.lean#L52-L72) | [conclusion L75](conclusion.tex#L75) |
| [`Recursive.algorithm`](../DFVS/Full.lean#L74-L75) | [guide L97](guide.tex#L97) |
| [`Recursive.algorithm_spec`](../DFVS/Full.lean#L77-L91) | [conclusion L78](conclusion.tex#L78), [guide L21](guide.tex#L21) |

### [Main](../DFVS/Main.lean)

| Lean declaration | Companion |
|---|---|
| [`dfvs`](../DFVS/Main.lean#L20-L21) | [guide L97](guide.tex#L97), [main L100](main.tex#L100) |
| [`proposition9`](../DFVS/Main.lean#L25-L37) | [algorithm L369](algorithm.tex#L369), [guide L35](guide.tex#L35) |
| [`theorem1_explicit`](../DFVS/Main.lean#L40-L44) | [guide L17](guide.tex#L17), [main L117](main.tex#L117) |
| [`theorem1`](../DFVS/Main.lean#L47-L51) | [guide L17](guide.tex#L17), [main L117](main.tex#L117) |
| [`theorem2`](../DFVS/Main.lean#L55-L60) | [compression L305](compression.tex#L305), [guide L19](guide.tex#L19), [main L116](main.tex#L116) |
| [`no_answer_iff`](../DFVS/Main.lean#L62-L68) | [conclusion L92](conclusion.tex#L92), [guide L19](guide.tex#L19), [main L117](main.tex#L117) |
| [`multigraph`](../DFVS/Main.lean#L71-L84) | [compression L253](compression.tex#L253), [guide L19](guide.tex#L19), [main L118](main.tex#L118) |
| [`dfas`](../DFVS/Main.lean#L87-L89) | [compression L303](compression.tex#L303), [main L109](main.tex#L109) |
| [`corollary10`](../DFVS/Main.lean#L91-L116) | [compression L309](compression.tex#L309), [conclusion L112](conclusion.tex#L112), [guide L37](guide.tex#L37), [main L118](main.tex#L118) |
| [`corollary10_coarse`](../DFVS/Main.lean#L118-L122) | [guide L37](guide.tex#L37), [main L118](main.tex#L118) |
