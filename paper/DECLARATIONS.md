# Declaration index

Lean reports **16,041 declarations** in the project, including the Word-RAM modules and elaborator-generated names. This index covers all **7,132** with source locations. The manuscript cites **1772 distinct declarations** directly. The remaining rows include local lemmas, auxiliary definitions and generated eliminators.

Each name links to its full declaration. For theorems, the statement and proof links select the corresponding lines separately. The right column links to margin tabs and inline mentions in the manuscript. For supporting declarations the section heading gives the surrounding argument. Names omit the common `DFVS.` prefix. The audit also checks declarations without source locations.

The anonymous examples in [Tests.lean](../Tests.lean) are separate from the library. Their links appear in [Section 10.3](conclusion.tex#L146) and [Section 11](ram.tex#L291).

Regenerate this file with `./paper/build.sh`.

## [2. Extremal depths and the separator sweep](layers.tex)

### [Basic](../DFVS/Basic.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Pos`](../DFVS/Basic.lean#L12-L13) | [layers L18](layers.tex#L18) |
| [`FVS`](../DFVS/Basic.lean#L15) | [layers L24](layers.tex#L24) |
| [`Pos.mono`](../DFVS/Basic.lean#L17-L20) · [statement](../DFVS/Basic.lean#L17) · [proof](../DFVS/Basic.lean#L18-L20) | [layers L33](layers.tex#L33) |
| [`Pos.left`](../DFVS/Basic.lean#L22-L25) · [statement](../DFVS/Basic.lean#L22) · [proof](../DFVS/Basic.lean#L23-L25) | §2 |
| [`Pos.right`](../DFVS/Basic.lean#L27-L30) · [statement](../DFVS/Basic.lean#L27) · [proof](../DFVS/Basic.lean#L28-L30) | §2 |
| [`Pos.trans`](../DFVS/Basic.lean#L32-L33) · [statement](../DFVS/Basic.lean#L32) · [proof](../DFVS/Basic.lean#L33) | §2 |
| [`FVS.mono`](../DFVS/Basic.lean#L35-L36) · [statement](../DFVS/Basic.lean#L35) · [proof](../DFVS/Basic.lean#L36) | §2 |
| [`Reach`](../DFVS/Basic.lean#L41-L42) | [layers L27](layers.tex#L27) |
| [`mem_Reach`](../DFVS/Basic.lean#L44-L45) · [statement](../DFVS/Basic.lean#L44) · [proof](../DFVS/Basic.lean#L45) | §2 |
| [`front`](../DFVS/Basic.lean#L51-L52) | [layers L129](layers.tex#L129), [reachscan L77](reachscan.tex#L77) |
| [`mem_front`](../DFVS/Basic.lean#L54-L55) · [statement](../DFVS/Basic.lean#L54) · [proof](../DFVS/Basic.lean#L55) | §2 |
| [`Sep`](../DFVS/Basic.lean#L57-L58) | [layers L140](layers.tex#L140) |
| [`Important`](../DFVS/Basic.lean#L60-L63) | [layers L140](layers.tex#L140) |
| [`front_anti`](../DFVS/Basic.lean#L65-L69) · [statement](../DFVS/Basic.lean#L65-L66) · [proof](../DFVS/Basic.lean#L67-L69) | §2 |
| [`maximal_region`](../DFVS/Basic.lean#L72-L93) · [statement](../DFVS/Basic.lean#L72-L76) · [proof](../DFVS/Basic.lean#L77-L93) | [layers L147](layers.tex#L147) |
| [`dominates`](../DFVS/Basic.lean#L95-L97) · [statement](../DFVS/Basic.lean#L95-L96) · [proof](../DFVS/Basic.lean#L97) | [cuts L210](cuts.tex#L210), [guide L24](guide.tex#L24), [layers L143](layers.tex#L143), [layers L147](layers.tex#L147) |

### [Depth](../DFVS/Depth.lean)

| Lean declaration | Manuscript |
|---|---|
| [`layer`](../DFVS/Depth.lean#L19-L20) | §2 |
| [`active`](../DFVS/Depth.lean#L22-L23) | §2 |
| [`block`](../DFVS/Depth.lean#L25-L26) | §2 |
| [`mem_layer`](../DFVS/Depth.lean#L28-L29) · [statement](../DFVS/Depth.lean#L28-L29) · [proof](../DFVS/Depth.lean#L29) | §2 |
| [`mem_active`](../DFVS/Depth.lean#L31-L32) · [statement](../DFVS/Depth.lean#L31-L32) · [proof](../DFVS/Depth.lean#L32) | §2 |
| [`mem_block`](../DFVS/Depth.lean#L34-L35) · [statement](../DFVS/Depth.lean#L34-L35) · [proof](../DFVS/Depth.lean#L35) | §2 |
| [`Compatible`](../DFVS/Depth.lean#L37-L38) | [layers L47](layers.tex#L47) |
| [`IsDepth.mk`](../DFVS/Depth.lean#L40) | §2 |
| [`IsDepth`](../DFVS/Depth.lean#L40-L43) | [layers L46](layers.tex#L46) |
| [`IsDepth.casesOn`](../DFVS/Depth.lean#L40-L43) | §2 |
| [`IsDepth.rec`](../DFVS/Depth.lean#L40-L43) | §2 |
| [`IsDepth.recOn`](../DFVS/Depth.lean#L40-L43) | §2 |
| [`IsDepth.positive`](../DFVS/Depth.lean#L41) | §2 |
| [`IsDepth.compat`](../DFVS/Depth.lean#L42) | §2 |
| [`IsDepth.prev`](../DFVS/Depth.lean#L43) | §2 |
| [`IsDepth.le`](../DFVS/Depth.lean#L45-L53) · [statement](../DFVS/Depth.lean#L45-L46) · [proof](../DFVS/Depth.lean#L47-L53) | [layers L76](layers.tex#L76) |
| [`IsDepth.unique`](../DFVS/Depth.lean#L55-L57) · [statement](../DFVS/Depth.lean#L55-L56) · [proof](../DFVS/Depth.lean#L57) | [layers L76](layers.tex#L76) |
| [`IsDepth.ancestor`](../DFVS/Depth.lean#L59-L70) · [statement](../DFVS/Depth.lean#L59-L61) · [proof](../DFVS/Depth.lean#L62-L70) | [guide L26](guide.tex#L26), [layers L115](layers.tex#L115) |
| [`IsDepth.height`](../DFVS/Depth.lean#L72-L88) · [statement](../DFVS/Depth.lean#L72-L74) · [proof](../DFVS/Depth.lean#L75-L88) | [layers L120](layers.tex#L120) |
| [`Extremal.mk`](../DFVS/Depth.lean#L91) | §2 |
| [`Extremal`](../DFVS/Depth.lean#L91-L94) | [layers L97](layers.tex#L97) |
| [`Extremal.casesOn`](../DFVS/Depth.lean#L91-L94) | §2 |
| [`Extremal.rec`](../DFVS/Depth.lean#L91-L94) | §2 |
| [`Extremal.recOn`](../DFVS/Depth.lean#L91-L94) | §2 |
| [`Extremal.positive`](../DFVS/Depth.lean#L92) | §2 |
| [`Extremal.minimal`](../DFVS/Depth.lean#L93) | §2 |
| [`ranking_exists`](../DFVS/Depth.lean#L97-L110) (private) · [statement](../DFVS/Depth.lean#L97-L98) · [proof](../DFVS/Depth.lean#L99-L110) | §2 |
| [`extremal_exists`](../DFVS/Depth.lean#L112-L124) · [statement](../DFVS/Depth.lean#L112-L113) · [proof](../DFVS/Depth.lean#L114-L124) | [layers L79](layers.tex#L79), [layers L84](layers.tex#L84) |
| [`Extremal.rigid`](../DFVS/Depth.lean#L128-L156) · [statement](../DFVS/Depth.lean#L128-L129) · [proof](../DFVS/Depth.lean#L130-L156) | [guide L26](guide.tex#L26), [layers L79](layers.tex#L79), [layers L84](layers.tex#L84) |

### [Exchange](../DFVS/Exchange.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Pos.hit`](../DFVS/Exchange.lean#L16-L31) · [statement](../DFVS/Exchange.lean#L16-L17) · [proof](../DFVS/Exchange.lean#L18-L31) | [layers L43](layers.tex#L43), [layers L206](layers.tex#L206) |
| [`Compatible.fvs`](../DFVS/Exchange.lean#L35-L42) · [statement](../DFVS/Exchange.lean#L35) · [proof](../DFVS/Exchange.lean#L36-L42) | [layers L60](layers.tex#L60) |
| [`Processed`](../DFVS/Exchange.lean#L45-L46) | [layers L159](layers.tex#L159) |
| [`Processed.advance`](../DFVS/Exchange.lean#L50-L59) · [statement](../DFVS/Exchange.lean#L50-L52) · [proof](../DFVS/Exchange.lean#L53-L59) | [layers L168](layers.tex#L168) |
| [`boundary`](../DFVS/Exchange.lean#L62-L63) (private) | §2 |
| [`boundary_sub`](../DFVS/Exchange.lean#L65-L66) (private) · [statement](../DFVS/Exchange.lean#L65) · [proof](../DFVS/Exchange.lean#L66) | §2 |
| [`boundary_walk`](../DFVS/Exchange.lean#L68-L82) (private) · [statement](../DFVS/Exchange.lean#L68-L69) · [proof](../DFVS/Exchange.lean#L70-L82) | §2 |
| [`boundary_sep`](../DFVS/Exchange.lean#L84-L98) (private) · [statement](../DFVS/Exchange.lean#L84-L85) · [proof](../DFVS/Exchange.lean#L86-L98) | [layers L189](layers.tex#L189) |
| [`restored_mem`](../DFVS/Exchange.lean#L100-L117) (private) · [statement](../DFVS/Exchange.lean#L100-L102) · [proof](../DFVS/Exchange.lean#L103-L117) | [layers L199](layers.tex#L199) |
| [`push_layer`](../DFVS/Exchange.lean#L121-L161) · [statement](../DFVS/Exchange.lean#L121-L124) · [proof](../DFVS/Exchange.lean#L125-L161) | [guide L28](guide.tex#L28), [layers L171](layers.tex#L171), [layers L178](layers.tex#L178) |

### [Layers](../DFVS/Layers.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Sweep.mk`](../DFVS/Layers.lean#L17) | §2 |
| [`Sweep.mk.noConfusion`](../DFVS/Layers.lean#L17) | §2 |
| [`Sweep`](../DFVS/Layers.lean#L17-L32) | [layers L247](layers.tex#L247) |
| [`Sweep.casesOn`](../DFVS/Layers.lean#L17-L32) | §2 |
| [`Sweep.noConfusion`](../DFVS/Layers.lean#L17-L32) | §2 |
| [`Sweep.rec`](../DFVS/Layers.lean#L17-L32) | §2 |
| [`Sweep.recOn`](../DFVS/Layers.lean#L17-L32) | §2 |
| [`Sweep.ρ`](../DFVS/Layers.lean#L18) | §2 |
| [`Sweep.H`](../DFVS/Layers.lean#L19) | §2 |
| [`Sweep.C`](../DFVS/Layers.lean#L20) | §2 |
| [`Sweep.positive`](../DFVS/Layers.lean#L21) | §2 |
| [`Sweep.bounded`](../DFVS/Layers.lean#L22) | §2 |
| [`Sweep.height`](../DFVS/Layers.lean#L23) | §2 |
| [`Sweep.layers`](../DFVS/Layers.lean#L24) | §2 |
| [`Sweep.start`](../DFVS/Layers.lean#L25) | §2 |
| [`Sweep.anti`](../DFVS/Layers.lean#L26) | §2 |
| [`Sweep.budget`](../DFVS/Layers.lean#L27) | §2 |
| [`Sweep.disjoint`](../DFVS/Layers.lean#L28) | §2 |
| [`Sweep.fvs`](../DFVS/Layers.lean#L29) | §2 |
| [`Sweep.depth`](../DFVS/Layers.lean#L30) | §2 |
| [`Sweep.step`](../DFVS/Layers.lean#L31) | §2 |
| [`finish_sweep`](../DFVS/Layers.lean#L36-L79) (private) · [statement](../DFVS/Layers.lean#L36-L42) · [proof](../DFVS/Layers.lean#L43-L79) | [layers L233](layers.tex#L233) |
| [`sweep_exists`](../DFVS/Layers.lean#L83-L90) · [statement](../DFVS/Layers.lean#L83-L84) · [proof](../DFVS/Layers.lean#L85-L90) | [algorithm L228](algorithm.tex#L228), [guide L28](guide.tex#L28), [indexedsweep L269](indexedsweep.tex#L269), [layers L222](layers.tex#L222), [layers L233](layers.tex#L233) |
| [`Sweep.deleted`](../DFVS/Layers.lean#L96-L98) · [statement](../DFVS/Layers.lean#L96-L97) · [proof](../DFVS/Layers.lean#L98) | [layers L262](layers.tex#L262) |
| [`Sweep.deleted_card`](../DFVS/Layers.lean#L100-L102) · [statement](../DFVS/Layers.lean#L100-L101) · [proof](../DFVS/Layers.lean#L102) | [layers L262](layers.tex#L262) |
| [`Sweep.no_arc`](../DFVS/Layers.lean#L104-L111) · [statement](../DFVS/Layers.lean#L104-L105) · [proof](../DFVS/Layers.lean#L106-L111) | [layers L249](layers.tex#L249) |
| [`Sweep.recover`](../DFVS/Layers.lean#L115-L138) · [statement](../DFVS/Layers.lean#L115-L117) · [proof](../DFVS/Layers.lean#L118-L138) | [guide L30](guide.tex#L30), [layers L265](layers.tex#L265), [layers L274](layers.tex#L274) |

## [3. Enumerating cuts and counting terminal traces](cuts.tex)

### [Boundary](../DFVS/Boundary.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cut.boundary`](../DFVS/Boundary.lean#L17-L20) | §3 |
| [`Cut.mem_boundary`](../DFVS/Boundary.lean#L22-L31) · [statement](../DFVS/Boundary.lean#L22-L23) · [proof](../DFVS/Boundary.lean#L24-L31) | §3 |
| [`Cut.cost`](../DFVS/Boundary.lean#L35-L36) | §3 |
| [`Cut.closedOut`](../DFVS/Boundary.lean#L38-L39) (private) | §3 |
| [`Cut.mem_closedOut`](../DFVS/Boundary.lean#L41-L43) (private) · [statement](../DFVS/Boundary.lean#L41-L42) · [proof](../DFVS/Boundary.lean#L43) | §3 |
| [`Cut.closedOut_card`](../DFVS/Boundary.lean#L45-L50) (private) · [statement](../DFVS/Boundary.lean#L45-L46) · [proof](../DFVS/Boundary.lean#L47-L50) | §3 |
| [`Cut.closedOut_mono`](../DFVS/Boundary.lean#L52-L56) (private) · [statement](../DFVS/Boundary.lean#L52-L53) · [proof](../DFVS/Boundary.lean#L54-L56) | §3 |
| [`Cut.closedOut_union`](../DFVS/Boundary.lean#L58-L68) (private) · [statement](../DFVS/Boundary.lean#L58-L59) · [proof](../DFVS/Boundary.lean#L60-L68) | §3 |
| [`Cut.inter_card_modular`](../DFVS/Boundary.lean#L71-L77) (private) · [statement](../DFVS/Boundary.lean#L71-L72) · [proof](../DFVS/Boundary.lean#L73-L77) | §3 |
| [`Cut.submodular`](../DFVS/Boundary.lean#L79-L89) · [statement](../DFVS/Boundary.lean#L79-L80) · [proof](../DFVS/Boundary.lean#L81-L89) | [cuts L35](cuts.tex#L35), [cuts L43](cuts.tex#L43) |
| [`Cut.Farthest`](../DFVS/Boundary.lean#L93-L94) | §3 |
| [`Cut.minSide`](../DFVS/Boundary.lean#L96-L112) · [statement](../DFVS/Boundary.lean#L96-L98) · [proof](../DFVS/Boundary.lean#L99-L112) | §3 |
| [`Cut.farthest_le`](../DFVS/Boundary.lean#L114-L118) · [statement](../DFVS/Boundary.lean#L114-L115) · [proof](../DFVS/Boundary.lean#L116-L118) | §3 |

### [MinCutTree](../DFVS/MinCutTree.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cut.Legal`](../DFVS/MinCutTree.lean#L24-L25) | [cuts L60](cuts.tex#L60) |
| [`Cut.Internal`](../DFVS/MinCutTree.lean#L28-L29) | [cuts L69](cuts.tex#L69) |
| [`Cut.price`](../DFVS/MinCutTree.lean#L31) | §3 |
| [`Cut.price_eq`](../DFVS/MinCutTree.lean#L33-L34) · [statement](../DFVS/MinCutTree.lean#L33) · [proof](../DFVS/MinCutTree.lean#L34) | §3 |
| [`Cut.Cover`](../DFVS/MinCutTree.lean#L36-L40) | §3 |
| [`Cut.Req`](../DFVS/MinCutTree.lean#L44-L45) | [cuts L116](cuts.tex#L116), [flow L155](flow.tex#L155) |
| [`Cut.Req.join`](../DFVS/MinCutTree.lean#L50-L59) (private) · [statement](../DFVS/MinCutTree.lean#L50-L51) · [proof](../DFVS/MinCutTree.lean#L52-L59) | §3 |
| [`Cut.Req.meet`](../DFVS/MinCutTree.lean#L62-L69) (private) · [statement](../DFVS/MinCutTree.lean#L62-L63) · [proof](../DFVS/MinCutTree.lean#L64-L69) | §3 |
| [`Cut.Query`](../DFVS/MinCutTree.lean#L73) | §3 |
| [`Cut.QuerySpec`](../DFVS/MinCutTree.lean#L75-L81) | §3 |
| [`Cut.minimizers`](../DFVS/MinCutTree.lean#L87-L90) (private) | §3 |
| [`Cut.mem_minimizers`](../DFVS/MinCutTree.lean#L92-L96) (private) · [statement](../DFVS/MinCutTree.lean#L92-L94) · [proof](../DFVS/MinCutTree.lean#L95-L96) | §3 |
| [`Cut.union_minimizers`](../DFVS/MinCutTree.lean#L98-L116) (private) · [statement](../DFVS/MinCutTree.lean#L98-L100) · [proof](../DFVS/MinCutTree.lean#L101-L116) | §3 |
| [`Cut.farQuery`](../DFVS/MinCutTree.lean#L118-L121) | §3 |
| [`Cut.farQuery_spec`](../DFVS/MinCutTree.lean#L123-L151) · [statement](../DFVS/MinCutTree.lean#L123) · [proof](../DFVS/MinCutTree.lean#L124-L151) | [cuts L126](cuts.tex#L126) |
| [`Cut.firstVertex`](../DFVS/MinCutTree.lean#L154-L156) | §3 |
| [`Cut.firstVertex_spec`](../DFVS/MinCutTree.lean#L159-L173) · [statement](../DFVS/MinCutTree.lean#L159-L160) · [proof](../DFVS/MinCutTree.lean#L161-L173) | §3 |
| [`Cut.SearchResult.mk`](../DFVS/MinCutTree.lean#L177) | §3 |
| [`Cut.SearchResult.mk.noConfusion`](../DFVS/MinCutTree.lean#L177) | §3 |
| [`Cut.SearchResult`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.casesOn`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.noConfusion`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.rec`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.recOn`](../DFVS/MinCutTree.lean#L177-L179) | §3 |
| [`Cut.SearchResult.family`](../DFVS/MinCutTree.lean#L178) | §3 |
| [`Cut.SearchResult.calls`](../DFVS/MinCutTree.lean#L179) | §3 |
| [`Cut.search`](../DFVS/MinCutTree.lean#L184-L199) | §3 |
| [`Cut.search_bounds`](../DFVS/MinCutTree.lean#L202-L220) · [statement](../DFVS/MinCutTree.lean#L202-L205) · [proof](../DFVS/MinCutTree.lean#L206-L220) | [cuts L111](cuts.tex#L111) |
| [`Cut.search_cover`](../DFVS/MinCutTree.lean#L224-L300) · [statement](../DFVS/MinCutTree.lean#L224-L229) · [proof](../DFVS/MinCutTree.lean#L230-L300) | [cuts L111](cuts.tex#L111) |
| [`Cut.smallSides`](../DFVS/MinCutTree.lean#L302-L303) | §3 |
| [`Cut.smallSides_spec`](../DFVS/MinCutTree.lean#L305-L317) · [statement](../DFVS/MinCutTree.lean#L305-L308) · [proof](../DFVS/MinCutTree.lean#L309-L317) | [algorithm L294](algorithm.tex#L294), [cuts L98](cuts.tex#L98), [cuts L111](cuts.tex#L111) |

### [Enumerate](../DFVS/Enumerate.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cut.sides`](../DFVS/Enumerate.lean#L22-L23) | §3 |
| [`Cut.sides_card`](../DFVS/Enumerate.lean#L25-L26) · [statement](../DFVS/Enumerate.lean#L25) · [proof](../DFVS/Enumerate.lean#L26) | §3 |
| [`Cut.sides_cover`](../DFVS/Enumerate.lean#L28-L29) · [statement](../DFVS/Enumerate.lean#L28) · [proof](../DFVS/Enumerate.lean#L29) | §3 |
| [`Cut.cover_exists`](../DFVS/Enumerate.lean#L31-L33) · [statement](../DFVS/Enumerate.lean#L31-L32) · [proof](../DFVS/Enumerate.lean#L33) | §3 |
| [`Cut.residual`](../DFVS/Enumerate.lean#L36) | §3 |
| [`Cut.pos_residual`](../DFVS/Enumerate.lean#L39-L48) · [statement](../DFVS/Enumerate.lean#L39-L40) · [proof](../DFVS/Enumerate.lean#L41-L48) | [primitives L28](primitives.tex#L28) |
| [`Cut.reach_residual`](../DFVS/Enumerate.lean#L50-L60) · [statement](../DFVS/Enumerate.lean#L50-L51) · [proof](../DFVS/Enumerate.lean#L52-L60) | §3 |
| [`Cut.src_reach`](../DFVS/Enumerate.lean#L63-L64) · [statement](../DFVS/Enumerate.lean#L63) · [proof](../DFVS/Enumerate.lean#L64) | §3 |
| [`Cut.reach_step`](../DFVS/Enumerate.lean#L67-L73) · [statement](../DFVS/Enumerate.lean#L67-L68) · [proof](../DFVS/Enumerate.lean#L69-L73) | §3 |
| [`Cut.boundary_reach`](../DFVS/Enumerate.lean#L75-L79) · [statement](../DFVS/Enumerate.lean#L75) · [proof](../DFVS/Enumerate.lean#L76-L79) | §3 |
| [`Cut.reach_internal`](../DFVS/Enumerate.lean#L81-L98) · [statement](../DFVS/Enumerate.lean#L81) · [proof](../DFVS/Enumerate.lean#L82-L98) | §3 |
| [`Cut.boundary_disjoint`](../DFVS/Enumerate.lean#L100-L102) · [statement](../DFVS/Enumerate.lean#L100) · [proof](../DFVS/Enumerate.lean#L101-L102) | §3 |
| [`Cut.reach_projection`](../DFVS/Enumerate.lean#L104-L116) · [statement](../DFVS/Enumerate.lean#L104) · [proof](../DFVS/Enumerate.lean#L105-L116) | §3 |
| [`Cut.internal_projection`](../DFVS/Enumerate.lean#L118-L123) · [statement](../DFVS/Enumerate.lean#L118-L119) · [proof](../DFVS/Enumerate.lean#L120-L123) | [cuts L93](cuts.tex#L93) |
| [`Cut.price_projection`](../DFVS/Enumerate.lean#L125-L129) · [statement](../DFVS/Enumerate.lean#L125-L126) · [proof](../DFVS/Enumerate.lean#L127-L129) | [indexedsweep L103](indexedsweep.tex#L103) |
| [`Cut.legal_reach`](../DFVS/Enumerate.lean#L132-L134) · [statement](../DFVS/Enumerate.lean#L132) · [proof](../DFVS/Enumerate.lean#L133-L134) | §3 |
| [`Cut.to_front`](../DFVS/Enumerate.lean#L136-L142) (private) · [statement](../DFVS/Enumerate.lean#L136-L137) · [proof](../DFVS/Enumerate.lean#L138-L142) | §3 |
| [`Cut.from_front`](../DFVS/Enumerate.lean#L144-L150) (private) · [statement](../DFVS/Enumerate.lean#L144-L145) · [proof](../DFVS/Enumerate.lean#L146-L150) | §3 |
| [`Cut.front_subset`](../DFVS/Enumerate.lean#L152-L155) (private) · [statement](../DFVS/Enumerate.lean#L152) · [proof](../DFVS/Enumerate.lean#L153-L155) | §3 |
| [`Cut.legal_front`](../DFVS/Enumerate.lean#L157-L163) (private) · [statement](../DFVS/Enumerate.lean#L157-L158) · [proof](../DFVS/Enumerate.lean#L159-L163) | §3 |
| [`Cut.boundary_sep`](../DFVS/Enumerate.lean#L165-L175) · [statement](../DFVS/Enumerate.lean#L165-L166) · [proof](../DFVS/Enumerate.lean#L167-L175) | §3 |
| [`Cut.important_boundary`](../DFVS/Enumerate.lean#L177-L181) · [statement](../DFVS/Enumerate.lean#L177-L179) · [proof](../DFVS/Enumerate.lean#L180-L181) | §3 |
| [`Cut.realized_of_cover`](../DFVS/Enumerate.lean#L183-L214) · [statement](../DFVS/Enumerate.lean#L183-L187) · [proof](../DFVS/Enumerate.lean#L188-L214) | [indexedsweep L58](indexedsweep.tex#L58) |
| [`Cut.realized`](../DFVS/Enumerate.lean#L216-L219) · [statement](../DFVS/Enumerate.lean#L216-L218) · [proof](../DFVS/Enumerate.lean#L219) | [cuts L186](cuts.tex#L186) |
| [`Cut.pool`](../DFVS/Enumerate.lean#L223-L224) | §3 |
| [`Cut.pool_card`](../DFVS/Enumerate.lean#L226-L227) · [statement](../DFVS/Enumerate.lean#L226) · [proof](../DFVS/Enumerate.lean#L227) | [algorithm L43](algorithm.tex#L43) |
| [`Cut.pool_sep`](../DFVS/Enumerate.lean#L229-L231) · [statement](../DFVS/Enumerate.lean#L229) · [proof](../DFVS/Enumerate.lean#L230-L231) | §3 |
| [`Cut.important_tie`](../DFVS/Enumerate.lean#L235-L248) (private) · [statement](../DFVS/Enumerate.lean#L235-L238) · [proof](../DFVS/Enumerate.lean#L239-L248) | §3 |
| [`Cut.smallFilter`](../DFVS/Enumerate.lean#L252-L256) | §3 |
| [`Cut.smallFilter_spec`](../DFVS/Enumerate.lean#L258-L278) · [statement](../DFVS/Enumerate.lean#L258-L259) · [proof](../DFVS/Enumerate.lean#L260-L278) | [algorithm L41](algorithm.tex#L41), [guide L24](guide.tex#L24) |
| [`separators`](../DFVS/Enumerate.lean#L285-L289) | §3 |
| [`mem_separators`](../DFVS/Enumerate.lean#L291-L297) · [statement](../DFVS/Enumerate.lean#L291-L292) · [proof](../DFVS/Enumerate.lean#L293-L297) | §3 |
| [`important_count`](../DFVS/Enumerate.lean#L300-L306) · [statement](../DFVS/Enumerate.lean#L300-L302) · [proof](../DFVS/Enumerate.lean#L303-L306) | [cuts L178](cuts.tex#L178), [cuts L186](cuts.tex#L186), [guide L24](guide.tex#L24) |
| [`card_separators`](../DFVS/Enumerate.lean#L308-L311) · [statement](../DFVS/Enumerate.lean#L308-L309) · [proof](../DFVS/Enumerate.lean#L310-L311) | §3 |

### [Candidate](../DFVS/Candidate.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cut.Feasible`](../DFVS/Candidate.lean#L17-L18) | §3 |
| [`Cut.gateSides`](../DFVS/Candidate.lean#L20-L24) | [cuts L224](cuts.tex#L224), [indexedsweep L105](indexedsweep.tex#L105) |
| [`Cut.mem_gateSides`](../DFVS/Candidate.lean#L26-L30) · [statement](../DFVS/Candidate.lean#L26-L28) · [proof](../DFVS/Candidate.lean#L29-L30) | §3 |
| [`Cut.gate_dominates`](../DFVS/Candidate.lean#L32-L44) · [statement](../DFVS/Candidate.lean#L32-L33) · [proof](../DFVS/Candidate.lean#L34-L44) | [cuts L238](cuts.tex#L238) |
| [`Cut.projected`](../DFVS/Candidate.lean#L46-L51) · [statement](../DFVS/Candidate.lean#L46-L47) · [proof](../DFVS/Candidate.lean#L48-L51) | [indexedsweep L103](indexedsweep.tex#L103) |
| [`Cut.gateSides_card`](../DFVS/Candidate.lean#L53-L63) · [statement](../DFVS/Candidate.lean#L53) · [proof](../DFVS/Candidate.lean#L54-L63) | §3 |
| [`Cut.source_clean`](../DFVS/Candidate.lean#L65-L77) (private) · [statement](../DFVS/Candidate.lean#L65-L66) · [proof](../DFVS/Candidate.lean#L67-L77) | §3 |
| [`candidate`](../DFVS/Candidate.lean#L86-L90) | [indexedsweep L98](indexedsweep.tex#L98) |
| [`candidate_iff`](../DFVS/Candidate.lean#L92-L95) · [statement](../DFVS/Candidate.lean#L92-L94) · [proof](../DFVS/Candidate.lean#L95) | §3 |
| [`candidate_spec`](../DFVS/Candidate.lean#L97-L102) · [statement](../DFVS/Candidate.lean#L97) · [proof](../DFVS/Candidate.lean#L98-L102) | §3 |
| [`mem_candidate`](../DFVS/Candidate.lean#L105-L119) · [statement](../DFVS/Candidate.lean#L105-L107) · [proof](../DFVS/Candidate.lean#L108-L119) | [cuts L271](cuts.tex#L271), [cuts L277](cuts.tex#L277), [guide L32](guide.tex#L32) |
| [`card_candidate`](../DFVS/Candidate.lean#L122-L140) · [statement](../DFVS/Candidate.lean#L122) · [proof](../DFVS/Candidate.lean#L123-L140) | [cuts L271](cuts.tex#L271), [cuts L277](cuts.tex#L277), [guide L32](guide.tex#L32) |
| [`card_candidate_sharp`](../DFVS/Candidate.lean#L143-L153) · [statement](../DFVS/Candidate.lean#L143-L144) · [proof](../DFVS/Candidate.lean#L145-L153) | [cuts L440](cuts.tex#L440), [guide L40](guide.tex#L40) |
| [`card_candidate_singleton`](../DFVS/Candidate.lean#L156-L171) · [statement](../DFVS/Candidate.lean#L156-L157) · [proof](../DFVS/Candidate.lean#L158-L171) | [cuts L445](cuts.tex#L445), [cuts L451](cuts.tex#L451), [cuts L491](cuts.tex#L491), [guide L42](guide.tex#L42) |

### [Pool](../DFVS/Pool.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cut.projectedSides`](../DFVS/Pool.lean#L21-L22) | §3 |
| [`Cut.projectedSides_card`](../DFVS/Pool.lean#L24-L25) · [statement](../DFVS/Pool.lean#L24) · [proof](../DFVS/Pool.lean#L25) | §3 |
| [`Cut.projectedSides_spec`](../DFVS/Pool.lean#L27-L31) · [statement](../DFVS/Pool.lean#L27-L28) · [proof](../DFVS/Pool.lean#L29-L31) | §3 |
| [`Cut.projectedSides_cover`](../DFVS/Pool.lean#L33-L38) · [statement](../DFVS/Pool.lean#L33-L34) · [proof](../DFVS/Pool.lean#L35-L38) | §3 |
| [`Cut.gateSides_eq_filter`](../DFVS/Pool.lean#L41-L56) · [statement](../DFVS/Pool.lean#L41-L43) · [proof](../DFVS/Pool.lean#L44-L56) | [cuts L253](cuts.tex#L253) |
| [`Cut.activeSides`](../DFVS/Pool.lean#L59-L60) | §3 |
| [`Cut.activeSides_eq`](../DFVS/Pool.lean#L62-L63) · [statement](../DFVS/Pool.lean#L62) · [proof](../DFVS/Pool.lean#L63) | [primitives L14](primitives.tex#L14) |
| [`Cut.seen`](../DFVS/Pool.lean#L65-L66) | [primitives L8](primitives.tex#L8), [ramreach L118](ramreach.tex#L118) |
| [`Cut.seen_eq`](../DFVS/Pool.lean#L68-L69) · [statement](../DFVS/Pool.lean#L68) · [proof](../DFVS/Pool.lean#L69) | [primitives L10](primitives.tex#L10) |
| [`Cut.aheadRun`](../DFVS/Pool.lean#L73-L74) | §3 |
| [`Cut.ahead`](../DFVS/Pool.lean#L76-L77) | [primitives L9](primitives.tex#L9), [ramreach L118](ramreach.tex#L118) |
| [`Cut.ahead_eq`](../DFVS/Pool.lean#L79-L84) · [statement](../DFVS/Pool.lean#L79) · [proof](../DFVS/Pool.lean#L80-L84) | [primitives L11](primitives.tex#L11), [primitives L17](primitives.tex#L17), [primitives L25](primitives.tex#L25) |
| [`Cut.ahead_visits`](../DFVS/Pool.lean#L86-L98) · [statement](../DFVS/Pool.lean#L86-L88) · [proof](../DFVS/Pool.lean#L89-L98) | [algorithm L263](algorithm.tex#L263), [primitives L17](primitives.tex#L17), [primitives L25](primitives.tex#L25) |
| [`Cut.filterBoundaries`](../DFVS/Pool.lean#L102-L107) | [primitives L33](primitives.tex#L33) |
| [`Cut.activeFilter`](../DFVS/Pool.lean#L109-L110) | [algorithm L44](algorithm.tex#L44) |
| [`Cut.activeFilter_eq`](../DFVS/Pool.lean#L112-L123) · [statement](../DFVS/Pool.lean#L112) · [proof](../DFVS/Pool.lean#L113-L123) | [algorithm L45](algorithm.tex#L45), [primitives L13](primitives.tex#L13) |
| [`Cut.flowSides`](../DFVS/Pool.lean#L127-L128) | §3 |
| [`Cut.flowSides_eq`](../DFVS/Pool.lean#L130-L131) · [statement](../DFVS/Pool.lean#L130) · [proof](../DFVS/Pool.lean#L131) | §3 |
| [`Cut.flowSides_cost`](../DFVS/Pool.lean#L133-L135) · [statement](../DFVS/Pool.lean#L133-L134) · [proof](../DFVS/Pool.lean#L135) | §3 |
| [`Cut.filterGates`](../DFVS/Pool.lean#L139-L142) | [primitives L34](primitives.tex#L34) |
| [`Cut.flowGateSides`](../DFVS/Pool.lean#L144-L145) | §3 |
| [`Cut.flowGateSides_eq`](../DFVS/Pool.lean#L147-L151) · [statement](../DFVS/Pool.lean#L147) · [proof](../DFVS/Pool.lean#L148-L151) | [primitives L12](primitives.tex#L12) |
| [`Cut.flowGateSides_card`](../DFVS/Pool.lean#L153-L155) · [statement](../DFVS/Pool.lean#L153) · [proof](../DFVS/Pool.lean#L154-L155) | §3 |
| [`Cut.cutPool`](../DFVS/Pool.lean#L157-L158) | §3 |
| [`Cut.cutPool_card`](../DFVS/Pool.lean#L160-L161) · [statement](../DFVS/Pool.lean#L160) · [proof](../DFVS/Pool.lean#L161) | §3 |
| [`Cut.cutPool_sep`](../DFVS/Pool.lean#L163-L165) · [statement](../DFVS/Pool.lean#L163) · [proof](../DFVS/Pool.lean#L164-L165) | §3 |
| [`Cut.region_eq`](../DFVS/Pool.lean#L167-L179) (private) · [statement](../DFVS/Pool.lean#L167-L168) · [proof](../DFVS/Pool.lean#L169-L179) | §3 |
| [`Cut.unique_dominator`](../DFVS/Pool.lean#L181-L189) (private) · [statement](../DFVS/Pool.lean#L181-L183) · [proof](../DFVS/Pool.lean#L184-L189) | §3 |
| [`fastCandidate`](../DFVS/Pool.lean#L195-L199) | [algorithm L63](algorithm.tex#L63) |
| [`fastCandidate_eq`](../DFVS/Pool.lean#L201-L203) · [statement](../DFVS/Pool.lean#L201-L202) · [proof](../DFVS/Pool.lean#L203) | [algorithm L63](algorithm.tex#L63), [cuts L268](cuts.tex#L268), [guide L32](guide.tex#L32) |
| [`separators_eq_filter`](../DFVS/Pool.lean#L206-L227) · [statement](../DFVS/Pool.lean#L206-L209) · [proof](../DFVS/Pool.lean#L210-L227) | [cuts L178](cuts.tex#L178), [cuts L186](cuts.tex#L186) |

### [Cut](../DFVS/Cut.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cut.erase_lower`](../DFVS/Cut.lean#L29-L35) (private) · [statement](../DFVS/Cut.lean#L29-L30) · [proof](../DFVS/Cut.lean#L31-L35) | §3 |
| [`Cut.erase_mark`](../DFVS/Cut.lean#L37-L39) · [statement](../DFVS/Cut.lean#L37-L38) · [proof](../DFVS/Cut.lean#L39) | §3 |
| [`Cut.erase_vertex`](../DFVS/Cut.lean#L41-L43) · [statement](../DFVS/Cut.lean#L41-L42) · [proof](../DFVS/Cut.lean#L43) | §3 |
| [`Cut.mark_farthest`](../DFVS/Cut.lean#L45-L52) · [statement](../DFVS/Cut.lean#L45-L46) · [proof](../DFVS/Cut.lean#L47-L52) | §3 |
| [`Cut.erase_farthest`](../DFVS/Cut.lean#L54-L61) · [statement](../DFVS/Cut.lean#L54-L55) · [proof](../DFVS/Cut.lean#L56-L61) | §3 |
| [`Cut.expand_cost`](../DFVS/Cut.lean#L63-L69) · [statement](../DFVS/Cut.lean#L63-L65) · [proof](../DFVS/Cut.lean#L66-L69) | §3 |
| [`Cut.force_cost`](../DFVS/Cut.lean#L71-L81) · [statement](../DFVS/Cut.lean#L71-L75) · [proof](../DFVS/Cut.lean#L76-L81) | §3 |
| [`Cut.weight`](../DFVS/Cut.lean#L83-L84) (private) | §3 |
| [`Cut.weight_mark`](../DFVS/Cut.lean#L86-L92) (private) · [statement](../DFVS/Cut.lean#L86-L87) · [proof](../DFVS/Cut.lean#L88-L92) | §3 |
| [`Cut.weight_force`](../DFVS/Cut.lean#L94-L107) (private) · [statement](../DFVS/Cut.lean#L94-L96) · [proof](../DFVS/Cut.lean#L97-L107) | §3 |
| [`Cut.weight_random`](../DFVS/Cut.lean#L109-L127) (private) · [statement](../DFVS/Cut.lean#L109-L112) · [proof](../DFVS/Cut.lean#L113-L127) | §3 |
| [`Cut.Valid.mk`](../DFVS/Cut.lean#L129) (private) | §3 |
| [`Cut.Valid`](../DFVS/Cut.lean#L129-L134) (private) | [cuts L326](cuts.tex#L326) |
| [`Cut.Valid.casesOn`](../DFVS/Cut.lean#L129-L134) (private) | §3 |
| [`Cut.Valid.rec`](../DFVS/Cut.lean#L129-L134) (private) | §3 |
| [`Cut.Valid.recOn`](../DFVS/Cut.lean#L129-L134) (private) | §3 |
| [`Cut.Valid.size`](../DFVS/Cut.lean#L130) (private) | §3 |
| [`Cut.Valid.marks`](../DFVS/Cut.lean#L131) (private) | §3 |
| [`Cut.Valid.live`](../DFVS/Cut.lean#L132) (private) | §3 |
| [`Cut.Valid.reach`](../DFVS/Cut.lean#L133) (private) | §3 |
| [`Cut.Valid.budget`](../DFVS/Cut.lean#L134) (private) | §3 |
| [`Cut.valid_mark`](../DFVS/Cut.lean#L136-L151) (private) · [statement](../DFVS/Cut.lean#L136-L138) · [proof](../DFVS/Cut.lean#L139-L151) | §3 |
| [`Cut.boundary_union`](../DFVS/Cut.lean#L153-L158) · [statement](../DFVS/Cut.lean#L153-L154) · [proof](../DFVS/Cut.lean#L155-L158) | §3 |
| [`Cut.valid_erase`](../DFVS/Cut.lean#L160-L169) (private) · [statement](../DFVS/Cut.lean#L160-L162) · [proof](../DFVS/Cut.lean#L163-L169) | §3 |
| [`Cut.valid_expand`](../DFVS/Cut.lean#L171-L177) (private) · [statement](../DFVS/Cut.lean#L171-L173) · [proof](../DFVS/Cut.lean#L174-L177) | §3 |
| [`Cut.mass`](../DFVS/Cut.lean#L179-L180) (private) | §3 |
| [`Cut.mass_mark`](../DFVS/Cut.lean#L182-L186) (private) · [statement](../DFVS/Cut.lean#L182-L183) · [proof](../DFVS/Cut.lean#L184-L186) | §3 |
| [`Cut.mass_branch`](../DFVS/Cut.lean#L188-L202) (private) · [statement](../DFVS/Cut.lean#L188-L194) · [proof](../DFVS/Cut.lean#L195-L202) | [cuts L409](cuts.tex#L409) |
| [`Cut.terminal`](../DFVS/Cut.lean#L204-L231) (private) · [statement](../DFVS/Cut.lean#L204-L207) · [proof](../DFVS/Cut.lean#L208-L231) | §3 |
| [`Cut.mass_bound`](../DFVS/Cut.lean#L235-L266) (private) · [statement](../DFVS/Cut.lean#L235-L238) · [proof](../DFVS/Cut.lean#L239-L266) | [cuts L310](cuts.tex#L310) |
| [`Cut.trace_bound`](../DFVS/Cut.lean#L271-L305) · [statement](../DFVS/Cut.lean#L271-L275) · [proof](../DFVS/Cut.lean#L276-L305) | [cuts L295](cuts.tex#L295), [cuts L310](cuts.tex#L310), [guide L40](guide.tex#L40) |
| [`Cut.singleMass`](../DFVS/Cut.lean#L315-L316) (private) | §3 |
| [`Cut.single_branch`](../DFVS/Cut.lean#L318-L342) (private) · [statement](../DFVS/Cut.lean#L318-L324) · [proof](../DFVS/Cut.lean#L325-L342) | §3 |
| [`Cut.single_mark`](../DFVS/Cut.lean#L344-L351) (private) · [statement](../DFVS/Cut.lean#L344-L346) · [proof](../DFVS/Cut.lean#L347-L351) | §3 |
| [`Cut.single_mark_step`](../DFVS/Cut.lean#L353-L372) (private) · [statement](../DFVS/Cut.lean#L353-L357) · [proof](../DFVS/Cut.lean#L358-L372) | §3 |
| [`Cut.single_bound`](../DFVS/Cut.lean#L374-L424) (private) · [statement](../DFVS/Cut.lean#L374-L377) · [proof](../DFVS/Cut.lean#L378-L424) | §3 |
| [`Cut.single_trace_bound`](../DFVS/Cut.lean#L428-L466) · [statement](../DFVS/Cut.lean#L428-L432) · [proof](../DFVS/Cut.lean#L433-L466) | [cuts L491](cuts.tex#L491) |

### [Tree](../DFVS/Tree.lean)

| Lean declaration | Manuscript |
|---|---|
| [`card_candidate_log`](../DFVS/Tree.lean#L21-L24) · [statement](../DFVS/Tree.lean#L21-L23) · [proof](../DFVS/Tree.lean#L24) | [branching L274](branching.tex#L274) |
| [`Tree.Node`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.casesOn`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.ctorElim`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.noConfusion`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.rec`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.recOn`](../DFVS/Tree.lean#L28-L32) | §3 |
| [`Tree.Node.root`](../DFVS/Tree.lean#L29) | §3 |
| [`Tree.Node.root.elim`](../DFVS/Tree.lean#L29) | §3 |
| [`Tree.Node.gate`](../DFVS/Tree.lean#L30) | §3 |
| [`Tree.Node.gate.elim`](../DFVS/Tree.lean#L30) | §3 |
| [`Tree.Node.gate.noConfusion`](../DFVS/Tree.lean#L30) | §3 |
| [`Tree.Node.copy`](../DFVS/Tree.lean#L31) | §3 |
| [`Tree.Node.copy.elim`](../DFVS/Tree.lean#L31) | §3 |
| [`Tree.Node.copy.noConfusion`](../DFVS/Tree.lean#L31) | §3 |
| [`Tree.instDecidableEqNode`](../DFVS/Tree.lean#L32) | §3 |
| [`Tree.instDecidableEqNode.decEq`](../DFVS/Tree.lean#L32) | §3 |
| [`Tree.instFintypeNode`](../DFVS/Tree.lean#L32) | §3 |
| [`Tree.edge`](../DFVS/Tree.lean#L39-L43) | §3 |
| [`Tree.leaves`](../DFVS/Tree.lean#L45-L46) | §3 |
| [`Tree.prune`](../DFVS/Tree.lean#L48-L49) | §3 |
| [`Tree.card_leaves`](../DFVS/Tree.lean#L52-L57) · [statement](../DFVS/Tree.lean#L52) · [proof](../DFVS/Tree.lean#L53-L57) | §3 |
| [`Tree.mem_leaves`](../DFVS/Tree.lean#L60-L61) · [statement](../DFVS/Tree.lean#L60) · [proof](../DFVS/Tree.lean#L61) | §3 |
| [`Tree.card_prune`](../DFVS/Tree.lean#L64-L68) · [statement](../DFVS/Tree.lean#L64) · [proof](../DFVS/Tree.lean#L65-L68) | §3 |
| [`Tree.prune_protected`](../DFVS/Tree.lean#L71-L79) · [statement](../DFVS/Tree.lean#L71-L72) · [proof](../DFVS/Tree.lean#L73-L79) | §3 |
| [`Tree.mem_prune`](../DFVS/Tree.lean#L82) · [statement](../DFVS/Tree.lean#L82) · [proof](../DFVS/Tree.lean#L82) | §3 |
| [`Tree.lift_pos`](../DFVS/Tree.lean#L85-L91) (private) · [statement](../DFVS/Tree.lean#L85-L86) · [proof](../DFVS/Tree.lean#L87-L91) | §3 |
| [`Tree.reach_copy`](../DFVS/Tree.lean#L93-L105) (private) · [statement](../DFVS/Tree.lean#L93-L94) · [proof](../DFVS/Tree.lean#L95-L105) | §3 |
| [`Tree.live`](../DFVS/Tree.lean#L107-L110) (private) | §3 |
| [`Tree.live_step`](../DFVS/Tree.lean#L112-L126) (private) · [statement](../DFVS/Tree.lean#L112-L113) · [proof](../DFVS/Tree.lean#L114-L126) | §3 |
| [`Tree.live_reach`](../DFVS/Tree.lean#L128-L138) (private) · [statement](../DFVS/Tree.lean#L128-L129) · [proof](../DFVS/Tree.lean#L130-L138) | §3 |
| [`Tree.isolate`](../DFVS/Tree.lean#L140-L156) · [statement](../DFVS/Tree.lean#L140-L141) · [proof](../DFVS/Tree.lean#L142-L156) | [cuts L509](cuts.tex#L509) |
| [`singleton_lower`](../DFVS/Tree.lean#L162-L181) · [statement](../DFVS/Tree.lean#L162-L165) · [proof](../DFVS/Tree.lean#L166-L181) | §3 |
| [`candidate_singleton_attained`](../DFVS/Tree.lean#L184-L199) · [statement](../DFVS/Tree.lean#L184-L186) · [proof](../DFVS/Tree.lean#L187-L199) | [cuts L514](cuts.tex#L514) |
| [`candidate_singleton_max`](../DFVS/Tree.lean#L202-L210) · [statement](../DFVS/Tree.lean#L202-L205) · [proof](../DFVS/Tree.lean#L206-L210) | [cuts L445](cuts.tex#L445), [cuts L451](cuts.tex#L451), [guide L42](guide.tex#L42) |

## [4. Realizing a cut query by integral flow](flow.tex)

### [FlowBasic](../DFVS/FlowBasic.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flow.Network.mk`](../DFVS/FlowBasic.lean#L10) | §4 |
| [`Flow.Network.mk.noConfusion`](../DFVS/FlowBasic.lean#L10) | §4 |
| [`Flow.Network`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.casesOn`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.noConfusion`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.rec`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.recOn`](../DFVS/FlowBasic.lean#L10-L15) | §4 |
| [`Flow.Network.src`](../DFVS/FlowBasic.lean#L11) | §4 |
| [`Flow.Network.dst`](../DFVS/FlowBasic.lean#L12) | §4 |
| [`Flow.Network.tail`](../DFVS/FlowBasic.lean#L13) | §4 |
| [`Flow.Network.head`](../DFVS/FlowBasic.lean#L14) | §4 |
| [`Flow.Network.cap`](../DFVS/FlowBasic.lean#L15) | §4 |
| [`Flow.Network.cut`](../DFVS/FlowBasic.lean#L19-L20) | §4 |
| [`Flow.Network.Side`](../DFVS/FlowBasic.lean#L22-L23) | §4 |

### [Path](../DFVS/Path.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flow.Network.Arc`](../DFVS/Path.lean#L20-L22) | §4 |
| [`Flow.Network.Can`](../DFVS/Path.lean#L24) | §4 |
| [`Flow.Network.Move`](../DFVS/Path.lean#L29-L32) | §4 |
| [`Flow.Network.Path`](../DFVS/Path.lean#L35-L39) | §4 |
| [`Flow.Network.Path.casesOn`](../DFVS/Path.lean#L35-L39) | §4 |
| [`Flow.Network.Path.rec`](../DFVS/Path.lean#L35-L39) | §4 |
| [`Flow.Network.Path.recOn`](../DFVS/Path.lean#L35-L39) | §4 |
| [`Flow.Network.Path.start`](../DFVS/Path.lean#L37) | §4 |
| [`Flow.Network.Path.extend`](../DFVS/Path.lean#L38-L39) | §4 |
| [`Flow.Network.Path.mem`](../DFVS/Path.lean#L41-L44) · [statement](../DFVS/Path.lean#L41) · [proof](../DFVS/Path.lean#L42-L44) | §4 |
| [`Flow.Network.Path.initial`](../DFVS/Path.lean#L46-L55) · [statement](../DFVS/Path.lean#L46-L47) · [proof](../DFVS/Path.lean#L48-L55) | §4 |
| [`Flow.Network.Path.fresh`](../DFVS/Path.lean#L58-L70) · [statement](../DFVS/Path.lean#L58-L59) · [proof](../DFVS/Path.lean#L60-L70) | [augment L77](augment.tex#L77), [indexedflow L102](indexedflow.tex#L102) |
| [`Flow.Network.Path.fresh_move`](../DFVS/Path.lean#L72-L79) (private) · [statement](../DFVS/Path.lean#L72-L73) · [proof](../DFVS/Path.lean#L74-L79) | §4 |
| [`Flow.Network.path_of_can`](../DFVS/Path.lean#L83-L91) · [statement](../DFVS/Path.lean#L83) · [proof](../DFVS/Path.lean#L84-L91) | [flow L32](flow.tex#L32), [flow L38](flow.tex#L38) |
| [`Flow.Network.remaining`](../DFVS/Path.lean#L93-L95) | §4 |
| [`Flow.Network.residual`](../DFVS/Path.lean#L99-L100) | §4 |
| [`Flow.Network.Move.bounded`](../DFVS/Path.lean#L103-L113) (private) · [statement](../DFVS/Path.lean#L103-L104) · [proof](../DFVS/Path.lean#L105-L113) | §4 |
| [`Flow.Network.Move.crossing`](../DFVS/Path.lean#L115-L130) (private) · [statement](../DFVS/Path.lean#L115-L117) · [proof](../DFVS/Path.lean#L118-L130) | §4 |
| [`Flow.Network.Path.invariant`](../DFVS/Path.lean#L132-L142) · [statement](../DFVS/Path.lean#L132-L135) · [proof](../DFVS/Path.lean#L136-L142) | [flow L57](flow.tex#L57) |
| [`Flow.Network.Feasible`](../DFVS/Path.lean#L145-L146) | [flow L23](flow.tex#L23) |
| [`Flow.Network.zero_feasible`](../DFVS/Path.lean#L151-L153) · [statement](../DFVS/Path.lean#L151) · [proof](../DFVS/Path.lean#L152-L153) | §4 |
| [`Flow.Network.Feasible.augment`](../DFVS/Path.lean#L155-L162) · [statement](../DFVS/Path.lean#L155-L156) · [proof](../DFVS/Path.lean#L157-L162) | [flow L32](flow.tex#L32), [flow L38](flow.tex#L38), [indexedflow L128](indexedflow.tex#L128) |
| [`Flow.Network.Feasible.lower`](../DFVS/Path.lean#L165-L167) · [statement](../DFVS/Path.lean#L165) · [proof](../DFVS/Path.lean#L166-L167) | §4 |

### [Augment](../DFVS/Augment.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flow.Network.Explore.Dart`](../DFVS/Augment.lean#L18) | §4 |
| [`Flow.Network.Explore.origin`](../DFVS/Augment.lean#L20-L21) | §4 |
| [`Flow.Network.Explore.target`](../DFVS/Augment.lean#L23-L24) | §4 |
| [`Flow.Network.Explore.enabled`](../DFVS/Augment.lean#L26-L27) | §4 |
| [`Flow.Network.Explore.change`](../DFVS/Augment.lean#L29-L30) | §4 |
| [`Flow.Network.Explore.arc_iff`](../DFVS/Augment.lean#L33-L41) · [statement](../DFVS/Augment.lean#L33-L34) · [proof](../DFVS/Augment.lean#L35-L41) | §4 |
| [`Flow.Network.Explore.move`](../DFVS/Augment.lean#L44-L53) (private) · [statement](../DFVS/Augment.lean#L44-L46) · [proof](../DFVS/Augment.lean#L47-L53) | §4 |
| [`Flow.Network.Explore.State.mk`](../DFVS/Augment.lean#L55) | §4 |
| [`Flow.Network.Explore.State.mk.noConfusion`](../DFVS/Augment.lean#L55) | §4 |
| [`Flow.Network.Explore.State`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.casesOn`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.noConfusion`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.rec`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.recOn`](../DFVS/Augment.lean#L55-L58) | §4 |
| [`Flow.Network.Explore.State.seen`](../DFVS/Augment.lean#L56) | §4 |
| [`Flow.Network.Explore.State.todo`](../DFVS/Augment.lean#L57) | §4 |
| [`Flow.Network.Explore.State.flow`](../DFVS/Augment.lean#L58) | §4 |
| [`Flow.Network.Explore.outgoing`](../DFVS/Augment.lean#L61) | §4 |
| [`Flow.Network.Explore.start`](../DFVS/Augment.lean#L63-L64) | §4 |
| [`Flow.Network.Explore.instDecidableEnabled`](../DFVS/Augment.lean#L66-L68) | §4 |
| [`Flow.Network.Explore.inspect`](../DFVS/Augment.lean#L70-L74) | §4 |
| [`Flow.Network.Explore.Good.mk`](../DFVS/Augment.lean#L76) | §4 |
| [`Flow.Network.Explore.Good`](../DFVS/Augment.lean#L76-L81) | [augment L65](augment.tex#L65) |
| [`Flow.Network.Explore.Good.casesOn`](../DFVS/Augment.lean#L76-L81) | §4 |
| [`Flow.Network.Explore.Good.rec`](../DFVS/Augment.lean#L76-L81) | §4 |
| [`Flow.Network.Explore.Good.recOn`](../DFVS/Augment.lean#L76-L81) | §4 |
| [`Flow.Network.Explore.Good.source`](../DFVS/Augment.lean#L77) | §4 |
| [`Flow.Network.Explore.Good.can`](../DFVS/Augment.lean#L78) | §4 |
| [`Flow.Network.Explore.Good.path`](../DFVS/Augment.lean#L79) | §4 |
| [`Flow.Network.Explore.Good.origin_seen`](../DFVS/Augment.lean#L80) | §4 |
| [`Flow.Network.Explore.Good.pending`](../DFVS/Augment.lean#L81) | §4 |
| [`Flow.Network.Explore.start_good`](../DFVS/Augment.lean#L83-L93) · [statement](../DFVS/Augment.lean#L83) · [proof](../DFVS/Augment.lean#L84-L93) | §4 |
| [`Flow.Network.Explore.Good.step`](../DFVS/Augment.lean#L97-L133) · [statement](../DFVS/Augment.lean#L97) · [proof](../DFVS/Augment.lean#L98-L133) | §4 |
| [`Flow.Network.Explore.available`](../DFVS/Augment.lean#L137-L138) | §4 |
| [`Flow.Network.Explore.mem_available`](../DFVS/Augment.lean#L140-L141) · [statement](../DFVS/Augment.lean#L140-L141) · [proof](../DFVS/Augment.lean#L141) | §4 |
| [`Flow.Network.Explore.Good.decrease`](../DFVS/Augment.lean#L143-L170) · [statement](../DFVS/Augment.lean#L143-L144) · [proof](../DFVS/Augment.lean#L145-L170) | [augment L90](augment.tex#L90) |
| [`Flow.Network.Explore.first`](../DFVS/Augment.lean#L173-L180) | §4 |
| [`Flow.Network.Explore.run`](../DFVS/Augment.lean#L182-L189) | §4 |
| [`Flow.Network.Explore.run_spec`](../DFVS/Augment.lean#L191-L210) · [statement](../DFVS/Augment.lean#L191-L193) · [proof](../DFVS/Augment.lean#L194-L210) | §4 |
| [`Flow.Network.Explore.Good.mem_iff`](../DFVS/Augment.lean#L213-L223) · [statement](../DFVS/Augment.lean#L213-L214) · [proof](../DFVS/Augment.lean#L215-L223) | §4 |
| [`Flow.Network.Explore.traverse`](../DFVS/Augment.lean#L225-L226) | §4 |
| [`Flow.Network.Explore.traverse_spec`](../DFVS/Augment.lean#L228-L235) · [statement](../DFVS/Augment.lean#L228-L231) · [proof](../DFVS/Augment.lean#L232-L235) | [augment L95](augment.tex#L95) |
| [`Flow.Network.augment`](../DFVS/Augment.lean#L241-L243) | [augment L106](augment.tex#L106) |
| [`Flow.Network.augment_none`](../DFVS/Augment.lean#L245-L247) · [statement](../DFVS/Augment.lean#L245-L246) · [proof](../DFVS/Augment.lean#L247) | [augment L56](augment.tex#L56), [augment L63](augment.tex#L63) |
| [`Flow.Network.augment_path`](../DFVS/Augment.lean#L249-L256) · [statement](../DFVS/Augment.lean#L249-L250) · [proof](../DFVS/Augment.lean#L251-L256) | [augment L56](augment.tex#L56), [augment L63](augment.tex#L63) |
| [`Flow.Network.augment_visits`](../DFVS/Augment.lean#L258-L260) · [statement](../DFVS/Augment.lean#L258-L259) · [proof](../DFVS/Augment.lean#L260) | [augment L56](augment.tex#L56), [augment L63](augment.tex#L63) |
| [`Flow.Network.Explore.Rows`](../DFVS/Augment.lean#L269) | §4 |
| [`Flow.Network.Explore.push`](../DFVS/Augment.lean#L271-L273) (private) | §4 |
| [`Flow.Network.Explore.push_row`](../DFVS/Augment.lean#L276-L286) (private) · [statement](../DFVS/Augment.lean#L276-L279) · [proof](../DFVS/Augment.lean#L280-L286) | §4 |
| [`Flow.Network.Explore.push_count`](../DFVS/Augment.lean#L289-L297) (private) · [statement](../DFVS/Augment.lean#L289-L291) · [proof](../DFVS/Augment.lean#L292-L297) | §4 |
| [`Flow.Network.Explore.collect`](../DFVS/Augment.lean#L299-L300) (private) | §4 |
| [`Flow.Network.Explore.row_nodup`](../DFVS/Augment.lean#L303-L305) (private) · [statement](../DFVS/Augment.lean#L303) · [proof](../DFVS/Augment.lean#L304-L305) | §4 |
| [`Flow.Network.Explore.rows`](../DFVS/Augment.lean#L308-L310) | [augment L20](augment.tex#L20) |
| [`Flow.Network.Explore.rows_eq`](../DFVS/Augment.lean#L313-L317) · [statement](../DFVS/Augment.lean#L313) · [proof](../DFVS/Augment.lean#L314-L317) | [augment L35](augment.tex#L35) |
| [`Flow.Network.Explore.rows_count`](../DFVS/Augment.lean#L320-L321) · [statement](../DFVS/Augment.lean#L320) · [proof](../DFVS/Augment.lean#L321) | [augment L36](augment.tex#L36), [recursive L282](recursive.tex#L282) |
| [`Flow.Network.Explore.inspectWith`](../DFVS/Augment.lean#L323-L328) (private) | §4 |
| [`Flow.Network.Explore.runWith`](../DFVS/Augment.lean#L330-L338) (private) | §4 |
| [`Flow.Network.Explore.runWith_eq`](../DFVS/Augment.lean#L340-L349) (private) · [statement](../DFVS/Augment.lean#L340-L341) · [proof](../DFVS/Augment.lean#L342-L349) | §4 |
| [`Flow.Network.Explore.traverseWith`](../DFVS/Augment.lean#L352-L353) | §4 |
| [`Flow.Network.Explore.traverseWith_eq`](../DFVS/Augment.lean#L355-L359) · [statement](../DFVS/Augment.lean#L355-L357) · [proof](../DFVS/Augment.lean#L358-L359) | §4 |
| [`Flow.Network.Explore.traverse_rows`](../DFVS/Augment.lean#L362-L364) · [statement](../DFVS/Augment.lean#L362-L363) · [proof](../DFVS/Augment.lean#L364) | [augment L101](augment.tex#L101) |

### [Flow](../DFVS/Flow.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flow.Network.closed_step`](../DFVS/Flow.lean#L23-L28) (private) · [statement](../DFVS/Flow.lean#L23-L24) · [proof](../DFVS/Flow.lean#L25-L28) | §4 |
| [`Flow.Network.reverse`](../DFVS/Flow.lean#L33-L34) | §4 |
| [`Flow.Network.reverse_can`](../DFVS/Flow.lean#L37-L43) · [statement](../DFVS/Flow.lean#L37) · [proof](../DFVS/Flow.lean#L38-L43) | §4 |
| [`Flow.Network.far`](../DFVS/Flow.lean#L46-L47) | §4 |
| [`Flow.Network.mem_far`](../DFVS/Flow.lean#L49-L52) · [statement](../DFVS/Flow.lean#L49) · [proof](../DFVS/Flow.lean#L50-L52) | [flow L95](flow.tex#L95) |
| [`Flow.Network.residual_far`](../DFVS/Flow.lean#L54-L70) (private) · [statement](../DFVS/Flow.lean#L54-L55) · [proof](../DFVS/Flow.lean#L56-L70) | §4 |
| [`Flow.Network.subset_far`](../DFVS/Flow.lean#L72-L77) (private) · [statement](../DFVS/Flow.lean#L72) · [proof](../DFVS/Flow.lean#L73-L77) | §4 |
| [`Flow.Network.Answer`](../DFVS/Flow.lean#L80-L84) | §4 |
| [`Flow.Network.answer_far`](../DFVS/Flow.lean#L86-L98) (private) · [statement](../DFVS/Flow.lean#L86-L87) · [proof](../DFVS/Flow.lean#L88-L98) | §4 |
| [`Flow.Network.send`](../DFVS/Flow.lean#L101-L102) | §4 |
| [`Flow.Network.send_path`](../DFVS/Flow.lean#L105-L110) · [statement](../DFVS/Flow.lean#L105-L106) · [proof](../DFVS/Flow.lean#L107-L110) | §4 |
| [`Flow.Network.send_spec`](../DFVS/Flow.lean#L113-L116) · [statement](../DFVS/Flow.lean#L113-L114) · [proof](../DFVS/Flow.lean#L115-L116) | §4 |
| [`Flow.Network.decideCanSend`](../DFVS/Flow.lean#L119-L121) | §4 |
| [`Flow.Network.execute`](../DFVS/Flow.lean#L125-L130) | [flow L127](flow.tex#L127) |
| [`Flow.Network.execute_bound`](../DFVS/Flow.lean#L132-L140) (private) · [statement](../DFVS/Flow.lean#L132-L133) · [proof](../DFVS/Flow.lean#L134-L140) | §4 |
| [`Flow.Network.execute_spec`](../DFVS/Flow.lean#L142-L160) (private) · [statement](../DFVS/Flow.lean#L142-L143) · [proof](../DFVS/Flow.lean#L144-L160) | [flow L103](flow.tex#L103) |
| [`Flow.Network.Capped.mk`](../DFVS/Flow.lean#L165) | §4 |
| [`Flow.Network.Capped.mk.noConfusion`](../DFVS/Flow.lean#L165) | §4 |
| [`Flow.Network.Capped`](../DFVS/Flow.lean#L165-L168) | §4 |
| [`Flow.Network.Capped.casesOn`](../DFVS/Flow.lean#L165-L168) | §4 |
| [`Flow.Network.Capped.noConfusion`](../DFVS/Flow.lean#L165-L168) | §4 |
| [`Flow.Network.Capped.rec`](../DFVS/Flow.lean#L165-L168) | §4 |
| [`Flow.Network.Capped.recOn`](../DFVS/Flow.lean#L165-L168) | §4 |
| [`Flow.Network.Capped.final`](../DFVS/Flow.lean#L166) | §4 |
| [`Flow.Network.Capped.tests`](../DFVS/Flow.lean#L167) | §4 |
| [`Flow.Network.Capped.visits`](../DFVS/Flow.lean#L168) | §4 |
| [`Flow.Network.capped`](../DFVS/Flow.lean#L170-L180) | [flow L125](flow.tex#L125) |
| [`Flow.Network.capped_spec`](../DFVS/Flow.lean#L182-L215) · [statement](../DFVS/Flow.lean#L182-L185) · [proof](../DFVS/Flow.lean#L186-L215) | [flow L114](flow.tex#L114), [flow L124](flow.tex#L124) |
| [`Flow.Network.augmentWith`](../DFVS/Flow.lean#L218-L221) | [augment L105](augment.tex#L105) |
| [`Flow.Network.cappedWith`](../DFVS/Flow.lean#L223-L233) | [flow L66](flow.tex#L66) |
| [`Flow.Network.cappedWith_eq`](../DFVS/Flow.lean#L236-L242) · [statement](../DFVS/Flow.lean#L236-L237) · [proof](../DFVS/Flow.lean#L238-L242) | [flow L141](flow.tex#L141), [recursive L296](recursive.tex#L296) |
| [`Flow.Network.farWithRows`](../DFVS/Flow.lean#L244-L246) | §4 |
| [`Flow.Network.farWithRows_eq`](../DFVS/Flow.lean#L248-L250) · [statement](../DFVS/Flow.lean#L248) · [proof](../DFVS/Flow.lean#L249-L250) | [flow L142](flow.tex#L142) |
| [`Flow.Network.indexed_cost`](../DFVS/Flow.lean#L255-L264) · [statement](../DFVS/Flow.lean#L255-L260) · [proof](../DFVS/Flow.lean#L261-L264) | [flow L114](flow.tex#L114), [flow L124](flow.tex#L124) |
| [`Flow.Network.query`](../DFVS/Flow.lean#L267-L268) | §4 |
| [`Flow.Network.calls`](../DFVS/Flow.lean#L270-L271) | §4 |
| [`Flow.Network.calls_le`](../DFVS/Flow.lean#L273-L274) · [statement](../DFVS/Flow.lean#L273) · [proof](../DFVS/Flow.lean#L274) | [flow L78](flow.tex#L78), [flow L85](flow.tex#L85) |
| [`Flow.Network.query_spec`](../DFVS/Flow.lean#L276-L282) · [statement](../DFVS/Flow.lean#L276-L280) · [proof](../DFVS/Flow.lean#L281-L282) | [flow L78](flow.tex#L78), [flow L85](flow.tex#L85) |

### [Network](../DFVS/Network.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cut.Net.Node`](../DFVS/Network.lean#L27) | §4 |
| [`Cut.Net.source`](../DFVS/Network.lean#L29) | §4 |
| [`Cut.Net.sink`](../DFVS/Network.lean#L30) | §4 |
| [`Cut.Net.orig`](../DFVS/Network.lean#L31) | §4 |
| [`Cut.Net.gate`](../DFVS/Network.lean#L32) | §4 |
| [`Cut.Net.edges`](../DFVS/Network.lean#L34-L35) | §4 |
| [`Cut.Net.Edge`](../DFVS/Network.lean#L37) | §4 |
| [`Cut.Net.wire`](../DFVS/Network.lean#L39-L46) | [flow L163](flow.tex#L163) |
| [`Cut.Net.network`](../DFVS/Network.lean#L48-L54) | §4 |
| [`Cut.Net.node_count`](../DFVS/Network.lean#L57-L59) · [statement](../DFVS/Network.lean#L57) · [proof](../DFVS/Network.lean#L58-L59) | [flow L179](flow.tex#L179) |
| [`Cut.Net.edge_count`](../DFVS/Network.lean#L62-L64) · [statement](../DFVS/Network.lean#L62) · [proof](../DFVS/Network.lean#L63-L64) | [flow L179](flow.tex#L179) |
| [`Cut.Net.capacities`](../DFVS/Network.lean#L66-L69) · [statement](../DFVS/Network.lean#L66-L68) · [proof](../DFVS/Network.lean#L69) | §4 |
| [`Cut.Net.encode`](../DFVS/Network.lean#L71-L76) | §4 |
| [`Cut.Net.mem_source`](../DFVS/Network.lean#L79) · [statement](../DFVS/Network.lean#L79) · [proof](../DFVS/Network.lean#L79) | §4 |
| [`Cut.Net.not_sink`](../DFVS/Network.lean#L82) · [statement](../DFVS/Network.lean#L82) · [proof](../DFVS/Network.lean#L82) | §4 |
| [`Cut.Net.mem_orig`](../DFVS/Network.lean#L85-L86) · [statement](../DFVS/Network.lean#L85) · [proof](../DFVS/Network.lean#L86) | §4 |
| [`Cut.Net.mem_gate`](../DFVS/Network.lean#L89-L90) · [statement](../DFVS/Network.lean#L89) · [proof](../DFVS/Network.lean#L90) | §4 |
| [`Cut.Net.decode`](../DFVS/Network.lean#L92-L93) | §4 |
| [`Cut.Net.mem_decode`](../DFVS/Network.lean#L95-L96) · [statement](../DFVS/Network.lean#L95) · [proof](../DFVS/Network.lean#L96) | §4 |
| [`Cut.Net.decode_encode`](../DFVS/Network.lean#L98-L100) · [statement](../DFVS/Network.lean#L98) · [proof](../DFVS/Network.lean#L99-L100) | §4 |
| [`Cut.Net.encode_side`](../DFVS/Network.lean#L102-L103) · [statement](../DFVS/Network.lean#L102-L103) · [proof](../DFVS/Network.lean#L103) | §4 |
| [`Cut.Net.piece`](../DFVS/Network.lean#L105-L108) (private) | §4 |
| [`Cut.Net.split_cut`](../DFVS/Network.lean#L110-L117) (private) · [statement](../DFVS/Network.lean#L110-L116) · [proof](../DFVS/Network.lean#L117) | §4 |
| [`Cut.Net.encode_cut`](../DFVS/Network.lean#L119-L157) · [statement](../DFVS/Network.lean#L119-L120) · [proof](../DFVS/Network.lean#L121-L157) | [flow L197](flow.tex#L197) |
| [`Cut.Net.forced`](../DFVS/Network.lean#L161-L170) (private) · [statement](../DFVS/Network.lean#L161-L164) · [proof](../DFVS/Network.lean#L165-L170) | §4 |
| [`Cut.Net.force_gate`](../DFVS/Network.lean#L172-L175) (private) · [statement](../DFVS/Network.lean#L172-L173) · [proof](../DFVS/Network.lean#L174-L175) | §4 |
| [`Cut.Net.decode_req`](../DFVS/Network.lean#L177-L193) · [statement](../DFVS/Network.lean#L177-L178) · [proof](../DFVS/Network.lean#L179-L193) | §4 |
| [`Cut.Net.sum_indicator_le`](../DFVS/Network.lean#L195-L204) (private) · [statement](../DFVS/Network.lean#L195-L196) · [proof](../DFVS/Network.lean#L197-L204) | §4 |
| [`Cut.Net.decode_le`](../DFVS/Network.lean#L206-L225) · [statement](../DFVS/Network.lean#L206-L208) · [proof](../DFVS/Network.lean#L209-L225) | [flow L207](flow.tex#L207) |
| [`Cut.Net.flowQuery`](../DFVS/Network.lean#L228-L229) | §4 |
| [`Cut.Net.flowQuery_eq`](../DFVS/Network.lean#L233-L261) · [statement](../DFVS/Network.lean#L233) · [proof](../DFVS/Network.lean#L234-L261) | [flow L183](flow.tex#L183), [flow L190](flow.tex#L190), [indexedflow L195](indexedflow.tex#L195) |
| [`Cut.Net.flowQuery_spec`](../DFVS/Network.lean#L263-L265) · [statement](../DFVS/Network.lean#L263) · [proof](../DFVS/Network.lean#L264-L265) | §4 |
| [`Cut.Net.search_eq`](../DFVS/Network.lean#L269-L273) · [statement](../DFVS/Network.lean#L269-L271) · [proof](../DFVS/Network.lean#L272-L273) | [flow L250](flow.tex#L250) |
| [`Cut.Net.pathSearches`](../DFVS/Network.lean#L277-L288) | [flow L248](flow.tex#L248) |
| [`Cut.Net.pathSearches_le`](../DFVS/Network.lean#L290-L306) · [statement](../DFVS/Network.lean#L290-L292) · [proof](../DFVS/Network.lean#L293-L306) | [algorithm L276](algorithm.tex#L276) |
| [`Cut.Net.pathSearches_bound`](../DFVS/Network.lean#L308-L312) · [statement](../DFVS/Network.lean#L308-L309) · [proof](../DFVS/Network.lean#L310-L312) | [flow L219](flow.tex#L219), [flow L228](flow.tex#L228) |
| [`Cut.Net.countedQuery`](../DFVS/Network.lean#L322-L326) (private) | [flow L229](flow.tex#L229) |
| [`Cut.Net.countedQuery_eq`](../DFVS/Network.lean#L328-L333) (private) · [statement](../DFVS/Network.lean#L328-L331) · [proof](../DFVS/Network.lean#L332-L333) | §4 |
| [`Cut.Net.countedSearch`](../DFVS/Network.lean#L337-L354) | [flow L246](flow.tex#L246), [guide L119](guide.tex#L119) |
| [`Cut.Net.countedSearch_eq`](../DFVS/Network.lean#L356-L370) · [statement](../DFVS/Network.lean#L356-L360) · [proof](../DFVS/Network.lean#L361-L370) | [flow L219](flow.tex#L219), [flow L228](flow.tex#L228) |

## [5. Graph traversals and cycle detection](primitives.tex)

### [ReachScan](../DFVS/ReachScan.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Scan.State.mk`](../DFVS/ReachScan.lean#L12) | §5 |
| [`Scan.State.mk.noConfusion`](../DFVS/ReachScan.lean#L12) | §5 |
| [`Scan.State`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.casesOn`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.noConfusion`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.rec`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.recOn`](../DFVS/ReachScan.lean#L12-L14) | §5 |
| [`Scan.State.seen`](../DFVS/ReachScan.lean#L13) | §5 |
| [`Scan.State.todo`](../DFVS/ReachScan.lean#L14) | §5 |
| [`Scan.done`](../DFVS/ReachScan.lean#L16) | §5 |
| [`Scan.Valid`](../DFVS/ReachScan.lean#L18-L19) | §5 |
| [`Scan.offer`](../DFVS/ReachScan.lean#L21-L22) | §5 |
| [`Scan.push`](../DFVS/ReachScan.lean#L24-L28) | §5 |
| [`Scan.offer_spec`](../DFVS/ReachScan.lean#L32-L58) · [statement](../DFVS/ReachScan.lean#L32-L34) · [proof](../DFVS/ReachScan.lean#L35-L58) | §5 |
| [`Scan.push_spec`](../DFVS/ReachScan.lean#L60-L72) · [statement](../DFVS/ReachScan.lean#L60-L63) · [proof](../DFVS/ReachScan.lean#L64-L72) | [reachscan L44](reachscan.tex#L44) |
| [`Scan.edge`](../DFVS/ReachScan.lean#L74) | §5 |
| [`Scan.step`](../DFVS/ReachScan.lean#L76-L77) | §5 |
| [`Scan.reached`](../DFVS/ReachScan.lean#L79-L80) | §5 |
| [`Scan.Inv.mk`](../DFVS/ReachScan.lean#L82) | §5 |
| [`Scan.Inv`](../DFVS/ReachScan.lean#L82-L86) | [reachscan L47](reachscan.tex#L47) |
| [`Scan.Inv.casesOn`](../DFVS/ReachScan.lean#L82-L86) | §5 |
| [`Scan.Inv.rec`](../DFVS/ReachScan.lean#L82-L86) | §5 |
| [`Scan.Inv.recOn`](../DFVS/ReachScan.lean#L82-L86) | §5 |
| [`Scan.Inv.valid`](../DFVS/ReachScan.lean#L83) | §5 |
| [`Scan.Inv.seeds`](../DFVS/ReachScan.lean#L84) | §5 |
| [`Scan.Inv.sound`](../DFVS/ReachScan.lean#L85) | §5 |
| [`Scan.Inv.closed`](../DFVS/ReachScan.lean#L86) | §5 |
| [`Scan.initial`](../DFVS/ReachScan.lean#L90-L99) · [statement](../DFVS/ReachScan.lean#L90-L92) · [proof](../DFVS/ReachScan.lean#L93-L99) | §5 |
| [`Scan.reached.outside`](../DFVS/ReachScan.lean#L102-L106) · [statement](../DFVS/ReachScan.lean#L102) · [proof](../DFVS/ReachScan.lean#L103-L106) | §5 |
| [`Scan.advance`](../DFVS/ReachScan.lean#L108-L137) · [statement](../DFVS/ReachScan.lean#L108-L111) · [proof](../DFVS/ReachScan.lean#L112-L137) | [reachscan L57](reachscan.tex#L57) |
| [`Scan.finish`](../DFVS/ReachScan.lean#L139-L145) · [statement](../DFVS/ReachScan.lean#L139-L140) · [proof](../DFVS/ReachScan.lean#L141-L145) | §5 |
| [`Scan.Result.mk`](../DFVS/ReachScan.lean#L147) | §5 |
| [`Scan.Result.mk.noConfusion`](../DFVS/ReachScan.lean#L147) | §5 |
| [`Scan.Result`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.casesOn`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.noConfusion`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.rec`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.recOn`](../DFVS/ReachScan.lean#L147-L151) | §5 |
| [`Scan.Result.seen`](../DFVS/ReachScan.lean#L148) | §5 |
| [`Scan.Result.order`](../DFVS/ReachScan.lean#L149) | §5 |
| [`Scan.Result.scans`](../DFVS/ReachScan.lean#L150) | §5 |
| [`Scan.Result.setup`](../DFVS/ReachScan.lean#L151) | §5 |
| [`Scan.visit`](../DFVS/ReachScan.lean#L153-L159) | §5 |
| [`Scan.Spec.mk`](../DFVS/ReachScan.lean#L161) | §5 |
| [`Scan.Spec`](../DFVS/ReachScan.lean#L161-L167) | §5 |
| [`Scan.Spec.casesOn`](../DFVS/ReachScan.lean#L161-L167) | §5 |
| [`Scan.Spec.rec`](../DFVS/ReachScan.lean#L161-L167) | §5 |
| [`Scan.Spec.recOn`](../DFVS/ReachScan.lean#L161-L167) | §5 |
| [`Scan.Spec.correct`](../DFVS/ReachScan.lean#L163) | §5 |
| [`Scan.Spec.unique`](../DFVS/ReachScan.lean#L164) | §5 |
| [`Scan.Spec.fresh`](../DFVS/ReachScan.lean#L165) | §5 |
| [`Scan.Spec.cover`](../DFVS/ReachScan.lean#L166) | §5 |
| [`Scan.Spec.cost`](../DFVS/ReachScan.lean#L167) | §5 |
| [`Scan.visit_spec`](../DFVS/ReachScan.lean#L171-L202) · [statement](../DFVS/ReachScan.lean#L171-L173) · [proof](../DFVS/ReachScan.lean#L174-L202) | [reachscan L36](reachscan.tex#L36) |
| [`Scan.entries`](../DFVS/ReachScan.lean#L204) | §5 |
| [`Scan.Spec.scans_le`](../DFVS/ReachScan.lean#L206-L210) · [statement](../DFVS/ReachScan.lean#L206-L207) · [proof](../DFVS/ReachScan.lean#L208-L210) | §5 |
| [`Scan.run`](../DFVS/ReachScan.lean#L212-L215) | [ramreach L44](ramreach.tex#L44), [reachscan L25](reachscan.tex#L25) |
| [`Scan.run_spec`](../DFVS/ReachScan.lean#L217-L222) · [statement](../DFVS/ReachScan.lean#L217-L218) · [proof](../DFVS/ReachScan.lean#L219-L222) | [reachscan L23](reachscan.tex#L23), [reachscan L36](reachscan.tex#L36) |
| [`Scan.run_scans`](../DFVS/ReachScan.lean#L224-L226) · [statement](../DFVS/ReachScan.lean#L224-L225) · [proof](../DFVS/ReachScan.lean#L226) | §5 |
| [`Scan.run_refl`](../DFVS/ReachScan.lean#L228-L232) · [statement](../DFVS/ReachScan.lean#L228-L229) · [proof](../DFVS/ReachScan.lean#L230-L232) | §5 |
| [`Scan.run_reach`](../DFVS/ReachScan.lean#L234-L250) · [statement](../DFVS/ReachScan.lean#L234-L235) · [proof](../DFVS/ReachScan.lean#L236-L250) | §5 |
| [`Scan.pushFirst`](../DFVS/ReachScan.lean#L254-L259) | §5 |
| [`Scan.first`](../DFVS/ReachScan.lean#L261-L262) | §5 |
| [`Scan.push_append`](../DFVS/ReachScan.lean#L265-L269) · [statement](../DFVS/ReachScan.lean#L265-L266) · [proof](../DFVS/ReachScan.lean#L267-L269) | §5 |
| [`Scan.pushFirst_spec`](../DFVS/ReachScan.lean#L272-L279) · [statement](../DFVS/ReachScan.lean#L272-L273) · [proof](../DFVS/ReachScan.lean#L274-L279) | [reachscan L88](reachscan.tex#L88) |
| [`Scan.pushFirst_cost`](../DFVS/ReachScan.lean#L282-L294) · [statement](../DFVS/ReachScan.lean#L282-L283) · [proof](../DFVS/ReachScan.lean#L284-L294) | [reachscan L94](reachscan.tex#L94) |
| [`Scan.positive`](../DFVS/ReachScan.lean#L296-L299) | [ramreach L44](ramreach.tex#L44), [reachscan L76](reachscan.tex#L76) |
| [`Scan.positive_spec`](../DFVS/ReachScan.lean#L301-L306) · [statement](../DFVS/ReachScan.lean#L301-L302) · [proof](../DFVS/ReachScan.lean#L303-L306) | §5 |
| [`Scan.pos_head`](../DFVS/ReachScan.lean#L309-L315) · [statement](../DFVS/ReachScan.lean#L309-L310) · [proof](../DFVS/ReachScan.lean#L311-L315) | [reachscan L84](reachscan.tex#L84) |
| [`Scan.positive_front`](../DFVS/ReachScan.lean#L317-L327) · [statement](../DFVS/ReachScan.lean#L317-L318) · [proof](../DFVS/ReachScan.lean#L319-L327) | [reachscan L82](reachscan.tex#L82) |
| [`Scan.positive_cost`](../DFVS/ReachScan.lean#L329-L335) · [statement](../DFVS/ReachScan.lean#L329-L331) · [proof](../DFVS/ReachScan.lean#L332-L335) | [reachscan L82](reachscan.tex#L82) |
| [`Scan.Represents.mk`](../DFVS/ReachScan.lean#L339) | §5 |
| [`Scan.Represents`](../DFVS/ReachScan.lean#L339-L341) | §5 |
| [`Scan.Represents.casesOn`](../DFVS/ReachScan.lean#L339-L341) | §5 |
| [`Scan.Represents.rec`](../DFVS/ReachScan.lean#L339-L341) | §5 |
| [`Scan.Represents.recOn`](../DFVS/ReachScan.lean#L339-L341) | §5 |
| [`Scan.Represents.exact_edge`](../DFVS/ReachScan.lean#L340) | §5 |
| [`Scan.Represents.simple`](../DFVS/ReachScan.lean#L341) | §5 |
| [`Scan.lists`](../DFVS/ReachScan.lean#L347-L348) | [main L192](main.tex#L192) |
| [`Scan.lists_represents`](../DFVS/ReachScan.lean#L351-L354) · [statement](../DFVS/ReachScan.lean#L351) · [proof](../DFVS/ReachScan.lean#L352-L354) | §5 |
| [`Scan.Represents.entries_eq`](../DFVS/ReachScan.lean#L356-L367) · [statement](../DFVS/ReachScan.lean#L356-L357) · [proof](../DFVS/ReachScan.lean#L358-L367) | [reachscan L20](reachscan.tex#L20) |
| [`Scan.Represents.reach`](../DFVS/ReachScan.lean#L369-L374) · [statement](../DFVS/ReachScan.lean#L369-L372) · [proof](../DFVS/ReachScan.lean#L373-L374) | [reachscan L23](reachscan.tex#L23), [reachscan L36](reachscan.tex#L36) |
| [`Scan.Represents.refl`](../DFVS/ReachScan.lean#L376-L378) · [statement](../DFVS/ReachScan.lean#L376-L377) · [proof](../DFVS/ReachScan.lean#L378) | [reachscan L65](reachscan.tex#L65) |
| [`Scan.Represents.front`](../DFVS/ReachScan.lean#L380-L385) · [statement](../DFVS/ReachScan.lean#L380-L383) · [proof](../DFVS/ReachScan.lean#L384-L385) | [primitives L29](primitives.tex#L29), [reachscan L75](reachscan.tex#L75), [reachscan L82](reachscan.tex#L82) |
| [`Scan.build`](../DFVS/ReachScan.lean#L390-L394) | [reachscan L13](reachscan.tex#L13) |
| [`Scan.build_spec`](../DFVS/ReachScan.lean#L397-L417) · [statement](../DFVS/ReachScan.lean#L397-L400) · [proof](../DFVS/ReachScan.lean#L401-L417) | §5 |
| [`Scan.build_represents`](../DFVS/ReachScan.lean#L420-L424) · [statement](../DFVS/ReachScan.lean#L420-L422) · [proof](../DFVS/ReachScan.lean#L423-L424) | [reachscan L18](reachscan.tex#L18) |

### [SCC](../DFVS/SCC.lean)

| Lean declaration | Manuscript |
|---|---|
| [`SCC.State.mk`](../DFVS/SCC.lean#L24) (private) | §5 |
| [`SCC.State.mk.noConfusion`](../DFVS/SCC.lean#L24) (private) | §5 |
| [`SCC.State`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.casesOn`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.noConfusion`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.rec`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.recOn`](../DFVS/SCC.lean#L24-L28) (private) | §5 |
| [`SCC.State.seen`](../DFVS/SCC.lean#L25) (private) | §5 |
| [`SCC.State.out`](../DFVS/SCC.lean#L26) (private) | §5 |
| [`SCC.State.tag`](../DFVS/SCC.lean#L27) (private) | §5 |
| [`SCC.State.tests`](../DFVS/SCC.lean#L28) (private) | §5 |
| [`SCC.start`](../DFVS/SCC.lean#L30) (private) | §5 |
| [`SCC.enter`](../DFVS/SCC.lean#L32-L33) (private) | §5 |
| [`SCC.leave`](../DFVS/SCC.lean#L35-L36) (private) | §5 |
| [`SCC.Ordered`](../DFVS/SCC.lean#L40-L44) (private) | §5 |
| [`SCC.Good.mk`](../DFVS/SCC.lean#L46) (private) | §5 |
| [`SCC.Good`](../DFVS/SCC.lean#L46-L48) (private) | §5 |
| [`SCC.Good.casesOn`](../DFVS/SCC.lean#L46-L48) (private) | §5 |
| [`SCC.Good.rec`](../DFVS/SCC.lean#L46-L48) (private) | §5 |
| [`SCC.Good.recOn`](../DFVS/SCC.lean#L46-L48) (private) | §5 |
| [`SCC.Good.closed`](../DFVS/SCC.lean#L47) (private) | §5 |
| [`SCC.Good.order`](../DFVS/SCC.lean#L48) (private) | §5 |
| [`SCC.good_start`](../DFVS/SCC.lean#L50-L51) (private) · [statement](../DFVS/SCC.lean#L50) · [proof](../DFVS/SCC.lean#L51) | §5 |
| [`SCC.adj`](../DFVS/SCC.lean#L55) (private) | [main L192](main.tex#L192) |
| [`SCC.mem_adj`](../DFVS/SCC.lean#L57-L58) (private) · [statement](../DFVS/SCC.lean#L57) · [proof](../DFVS/SCC.lean#L58) | §5 |
| [`SCC.visit`](../DFVS/SCC.lean#L62-L66) (private) | [scc L34](scc.tex#L34) |
| [`SCC.toll`](../DFVS/SCC.lean#L68-L69) (private) | §5 |
| [`SCC.Spec.mk`](../DFVS/SCC.lean#L71) (private) | §5 |
| [`SCC.Spec`](../DFVS/SCC.lean#L71-L81) (private) | §5 |
| [`SCC.Spec.casesOn`](../DFVS/SCC.lean#L71-L81) (private) | §5 |
| [`SCC.Spec.rec`](../DFVS/SCC.lean#L71-L81) (private) | §5 |
| [`SCC.Spec.recOn`](../DFVS/SCC.lean#L71-L81) (private) | §5 |
| [`SCC.Spec.good`](../DFVS/SCC.lean#L73) (private) | §5 |
| [`SCC.Spec.ext`](../DFVS/SCC.lean#L74) (private) | §5 |
| [`SCC.Spec.all`](../DFVS/SCC.lean#L75) (private) | §5 |
| [`SCC.Spec.out`](../DFVS/SCC.lean#L76) (private) | §5 |
| [`SCC.Spec.path`](../DFVS/SCC.lean#L77) (private) | §5 |
| [`SCC.Spec.old`](../DFVS/SCC.lean#L78) (private) | §5 |
| [`SCC.Spec.fresh`](../DFVS/SCC.lean#L79) (private) | §5 |
| [`SCC.Spec.len`](../DFVS/SCC.lean#L80) (private) | §5 |
| [`SCC.Spec.bill`](../DFVS/SCC.lean#L81) (private) | §5 |
| [`SCC.spec_cons`](../DFVS/SCC.lean#L85-L115) (private) · [statement](../DFVS/SCC.lean#L85-L86) · [proof](../DFVS/SCC.lean#L87-L115) | §5 |
| [`SCC.fold_spec`](../DFVS/SCC.lean#L117-L127) (private) · [statement](../DFVS/SCC.lean#L117-L121) · [proof](../DFVS/SCC.lean#L122-L127) | §5 |
| [`SCC.spec_skip`](../DFVS/SCC.lean#L129-L132) (private) · [statement](../DFVS/SCC.lean#L129-L130) · [proof](../DFVS/SCC.lean#L131-L132) | §5 |
| [`SCC.spec_leave`](../DFVS/SCC.lean#L137-L180) (private) · [statement](../DFVS/SCC.lean#L137-L138) · [proof](../DFVS/SCC.lean#L139-L180) | [scc L63](scc.tex#L63) |
| [`SCC.visit_spec`](../DFVS/SCC.lean#L182-L200) (private) · [statement](../DFVS/SCC.lean#L182-L184) · [proof](../DFVS/SCC.lean#L185-L200) | §5 |
| [`SCC.first`](../DFVS/SCC.lean#L204-L205) (private) | §5 |
| [`SCC.first_spec`](../DFVS/SCC.lean#L207-L218) (private) · [statement](../DFVS/SCC.lean#L207-L210) · [proof](../DFVS/SCC.lean#L211-L218) | §5 |
| [`SCC.sweep`](../DFVS/SCC.lean#L222-L224) (private) | §5 |
| [`SCC.Inv.mk`](../DFVS/SCC.lean#L226) (private) | §5 |
| [`SCC.Inv`](../DFVS/SCC.lean#L226-L232) (private) | §5 |
| [`SCC.Inv.casesOn`](../DFVS/SCC.lean#L226-L232) (private) | §5 |
| [`SCC.Inv.rec`](../DFVS/SCC.lean#L226-L232) (private) | §5 |
| [`SCC.Inv.recOn`](../DFVS/SCC.lean#L226-L232) (private) | §5 |
| [`SCC.Inv.good`](../DFVS/SCC.lean#L227) (private) | §5 |
| [`SCC.Inv.order`](../DFVS/SCC.lean#L228) (private) | §5 |
| [`SCC.Inv.rest`](../DFVS/SCC.lean#L229) (private) | §5 |
| [`SCC.Inv.small`](../DFVS/SCC.lean#L230) (private) | §5 |
| [`SCC.Inv.edge`](../DFVS/SCC.lean#L231) (private) | §5 |
| [`SCC.Inv.tied`](../DFVS/SCC.lean#L232) (private) | §5 |
| [`SCC.back`](../DFVS/SCC.lean#L235-L244) (private) · [statement](../DFVS/SCC.lean#L235-L236) · [proof](../DFVS/SCC.lean#L237-L244) | §5 |
| [`SCC.advance`](../DFVS/SCC.lean#L248-L281) (private) · [statement](../DFVS/SCC.lean#L248-L249) · [proof](../DFVS/SCC.lean#L250-L281) | [scc L86](scc.tex#L86) |
| [`SCC.sweep_spec`](../DFVS/SCC.lean#L283-L296) (private) · [statement](../DFVS/SCC.lean#L283-L286) · [proof](../DFVS/SCC.lean#L287-L296) | §5 |
| [`SCC.second`](../DFVS/SCC.lean#L298) (private) | §5 |
| [`SCC.second_spec`](../DFVS/SCC.lean#L300-L314) (private) · [statement](../DFVS/SCC.lean#L300-L302) · [proof](../DFVS/SCC.lean#L303-L314) | [scc L86](scc.tex#L86) |
| [`SCC.rank`](../DFVS/SCC.lean#L317) | [scc L12](scc.tex#L12) |
| [`SCC.small`](../DFVS/SCC.lean#L319-L320) · [statement](../DFVS/SCC.lean#L319) · [proof](../DFVS/SCC.lean#L320) | [scc L11](scc.tex#L11), [scc L24](scc.tex#L24), [scc L72](scc.tex#L72) |
| [`SCC.anti`](../DFVS/SCC.lean#L322-L327) · [statement](../DFVS/SCC.lean#L322-L323) · [proof](../DFVS/SCC.lean#L324-L327) | [scc L11](scc.tex#L11), [scc L24](scc.tex#L24) |
| [`SCC.tied`](../DFVS/SCC.lean#L329-L332) · [statement](../DFVS/SCC.lean#L329-L330) · [proof](../DFVS/SCC.lean#L331-L332) | [scc L11](scc.tex#L11), [scc L24](scc.tex#L24) |
| [`SCC.visits`](../DFVS/SCC.lean#L335) | §5 |
| [`SCC.visits_eq`](../DFVS/SCC.lean#L337-L344) · [statement](../DFVS/SCC.lean#L337-L338) · [proof](../DFVS/SCC.lean#L339-L344) | [scc L11](scc.tex#L11), [scc L24](scc.tex#L24) |

### [Cycle](../DFVS/Cycle.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cycle.live`](../DFVS/Cycle.lean#L17-L18) | §5 |
| [`Cycle.edges`](../DFVS/Cycle.lean#L20-L21) | §5 |
| [`Cycle.live_count_le`](../DFVS/Cycle.lean#L23-L26) · [statement](../DFVS/Cycle.lean#L23-L24) · [proof](../DFVS/Cycle.lean#L25-L26) | §5 |
| [`Cycle.marks`](../DFVS/Cycle.lean#L28-L29) | §5 |
| [`Cycle.marks_spec`](../DFVS/Cycle.lean#L31-L51) · [statement](../DFVS/Cycle.lean#L31-L34) · [proof](../DFVS/Cycle.lean#L35-L51) | [primitives L45](primitives.tex#L45), [primitives L52](primitives.tex#L52) |
| [`Cycle.cyclic`](../DFVS/Cycle.lean#L53-L54) | §5 |
| [`Cycle.mem_cyclic`](../DFVS/Cycle.lean#L56-L57) · [statement](../DFVS/Cycle.lean#L56) · [proof](../DFVS/Cycle.lean#L57) | §5 |
| [`Cycle.acyclic_iff`](../DFVS/Cycle.lean#L59-L60) · [statement](../DFVS/Cycle.lean#L59) · [proof](../DFVS/Cycle.lean#L60) | §5 |
| [`Cycle.decideFVS`](../DFVS/Cycle.lean#L63-L64) | [primitives L61](primitives.tex#L61) |
| [`Cycle.pivot`](../DFVS/Cycle.lean#L66-L69) | [primitives L61](primitives.tex#L61) |
| [`Cycle.pivot_spec`](../DFVS/Cycle.lean#L71-L73) · [statement](../DFVS/Cycle.lean#L71-L72) · [proof](../DFVS/Cycle.lean#L73) | [primitives L66](primitives.tex#L66) |
| [`Cycle.visits`](../DFVS/Cycle.lean#L75-L76) | [algorithm L390](algorithm.tex#L390) |
| [`Cycle.visits_le`](../DFVS/Cycle.lean#L78-L84) · [statement](../DFVS/Cycle.lean#L78-L79) · [proof](../DFVS/Cycle.lean#L80-L84) | [primitives L45](primitives.tex#L45), [primitives L52](primitives.tex#L52) |

## [6. Encoding and counting the branches](branching.tex)

### [Hierarchy](../DFVS/Hierarchy.lean)

| Lean declaration | Manuscript |
|---|---|
| [`tower`](../DFVS/Hierarchy.lean#L19-L21) | [main L121](main.tex#L121) |
| [`tower_zero`](../DFVS/Hierarchy.lean#L23) · [statement](../DFVS/Hierarchy.lean#L23) · [proof](../DFVS/Hierarchy.lean#L23) | §6 |
| [`tower_succ`](../DFVS/Hierarchy.lean#L24) · [statement](../DFVS/Hierarchy.lean#L24) · [proof](../DFVS/Hierarchy.lean#L24) | §6 |
| [`tower_strictMono`](../DFVS/Hierarchy.lean#L26-L27) · [statement](../DFVS/Hierarchy.lean#L26) · [proof](../DFVS/Hierarchy.lean#L27) | §6 |
| [`tower_ge`](../DFVS/Hierarchy.lean#L29-L33) · [statement](../DFVS/Hierarchy.lean#L29) · [proof](../DFVS/Hierarchy.lean#L30-L33) | §6 |
| [`tower_pos`](../DFVS/Hierarchy.lean#L35-L36) · [statement](../DFVS/Hierarchy.lean#L35) · [proof](../DFVS/Hierarchy.lean#L36) | §6 |
| [`tower_dvd`](../DFVS/Hierarchy.lean#L38-L44) · [statement](../DFVS/Hierarchy.lean#L38) · [proof](../DFVS/Hierarchy.lean#L39-L44) | §6 |
| [`period`](../DFVS/Hierarchy.lean#L46) | §6 |
| [`period_zero`](../DFVS/Hierarchy.lean#L48) · [statement](../DFVS/Hierarchy.lean#L48) · [proof](../DFVS/Hierarchy.lean#L48) | §6 |
| [`period_pos`](../DFVS/Hierarchy.lean#L49) · [statement](../DFVS/Hierarchy.lean#L49) · [proof](../DFVS/Hierarchy.lean#L49) | §6 |
| [`tower_le_period`](../DFVS/Hierarchy.lean#L50) · [statement](../DFVS/Hierarchy.lean#L50) · [proof](../DFVS/Hierarchy.lean#L50) | §6 |
| [`period_dvd`](../DFVS/Hierarchy.lean#L51) · [statement](../DFVS/Hierarchy.lean#L51) · [proof](../DFVS/Hierarchy.lean#L51) | §6 |
| [`period_mono`](../DFVS/Hierarchy.lean#L52-L53) · [statement](../DFVS/Hierarchy.lean#L52) · [proof](../DFVS/Hierarchy.lean#L53) | §6 |
| [`period_succ`](../DFVS/Hierarchy.lean#L54-L55) · [statement](../DFVS/Hierarchy.lean#L54) · [proof](../DFVS/Hierarchy.lean#L55) | §6 |
| [`tower_exists`](../DFVS/Hierarchy.lean#L57-L58) (private) · [statement](../DFVS/Hierarchy.lean#L57) · [proof](../DFVS/Hierarchy.lean#L58) | §6 |
| [`logStar`](../DFVS/Hierarchy.lean#L60) | [main L121](main.tex#L121) |
| [`le_tower_logStar`](../DFVS/Hierarchy.lean#L61) · [statement](../DFVS/Hierarchy.lean#L61) · [proof](../DFVS/Hierarchy.lean#L61) | §6 |
| [`logStar_le`](../DFVS/Hierarchy.lean#L62) · [statement](../DFVS/Hierarchy.lean#L62) · [proof](../DFVS/Hierarchy.lean#L62) | §6 |
| [`logStar_mono`](../DFVS/Hierarchy.lean#L63) · [statement](../DFVS/Hierarchy.lean#L63) · [proof](../DFVS/Hierarchy.lean#L63) | §6 |
| [`logStar_succ`](../DFVS/Hierarchy.lean#L64-L65) · [statement](../DFVS/Hierarchy.lean#L64) · [proof](../DFVS/Hierarchy.lean#L65) | [branching L86](branching.tex#L86) |
| [`logStar_le_self`](../DFVS/Hierarchy.lean#L66-L67) · [statement](../DFVS/Hierarchy.lean#L66) · [proof](../DFVS/Hierarchy.lean#L67) | §6 |
| [`logStar_zero`](../DFVS/Hierarchy.lean#L68) · [statement](../DFVS/Hierarchy.lean#L68) · [proof](../DFVS/Hierarchy.lean#L68) | §6 |
| [`logStar_one`](../DFVS/Hierarchy.lean#L69) · [statement](../DFVS/Hierarchy.lean#L69) · [proof](../DFVS/Hierarchy.lean#L69) | §6 |
| [`period_exists`](../DFVS/Hierarchy.lean#L71-L72) (private) · [statement](../DFVS/Hierarchy.lean#L71) · [proof](../DFVS/Hierarchy.lean#L72) | §6 |
| [`levels`](../DFVS/Hierarchy.lean#L75) | §6 |
| [`le_period_levels`](../DFVS/Hierarchy.lean#L76) · [statement](../DFVS/Hierarchy.lean#L76) · [proof](../DFVS/Hierarchy.lean#L76) | §6 |
| [`levels_le`](../DFVS/Hierarchy.lean#L77) · [statement](../DFVS/Hierarchy.lean#L77) · [proof](../DFVS/Hierarchy.lean#L77) | §6 |
| [`levels_le_logStar`](../DFVS/Hierarchy.lean#L78-L79) · [statement](../DFVS/Hierarchy.lean#L78) · [proof](../DFVS/Hierarchy.lean#L79) | §6 |
| [`levels_pos`](../DFVS/Hierarchy.lean#L80-L84) · [statement](../DFVS/Hierarchy.lean#L80) · [proof](../DFVS/Hierarchy.lean#L81-L84) | §6 |
| [`starts`](../DFVS/Hierarchy.lean#L91-L92) | §6 |
| [`mem_starts`](../DFVS/Hierarchy.lean#L94-L96) · [statement](../DFVS/Hierarchy.lean#L94-L95) · [proof](../DFVS/Hierarchy.lean#L96) | §6 |
| [`one_mem_starts`](../DFVS/Hierarchy.lean#L98-L99) · [statement](../DFVS/Hierarchy.lean#L98) · [proof](../DFVS/Hierarchy.lean#L99) | §6 |
| [`starts_root`](../DFVS/Hierarchy.lean#L101-L104) · [statement](../DFVS/Hierarchy.lean#L101) · [proof](../DFVS/Hierarchy.lean#L102-L104) | §6 |
| [`starts_zero`](../DFVS/Hierarchy.lean#L106-L112) · [statement](../DFVS/Hierarchy.lean#L106) · [proof](../DFVS/Hierarchy.lean#L107-L112) | §6 |
| [`starts_nested`](../DFVS/Hierarchy.lean#L114-L118) · [statement](../DFVS/Hierarchy.lean#L114) · [proof](../DFVS/Hierarchy.lean#L115-L118) | §6 |
| [`nextStarts`](../DFVS/Hierarchy.lean#L120-L121) (private) | §6 |
| [`stop`](../DFVS/Hierarchy.lean#L124-L125) | §6 |
| [`next_spec`](../DFVS/Hierarchy.lean#L127-L137) (private) · [statement](../DFVS/Hierarchy.lean#L127-L129) · [proof](../DFVS/Hierarchy.lean#L130-L137) | §6 |
| [`stop_bounds`](../DFVS/Hierarchy.lean#L139-L145) · [statement](../DFVS/Hierarchy.lean#L139-L140) · [proof](../DFVS/Hierarchy.lean#L141-L145) | §6 |
| [`stop_lt`](../DFVS/Hierarchy.lean#L147-L152) · [statement](../DFVS/Hierarchy.lean#L147-L148) · [proof](../DFVS/Hierarchy.lean#L149-L152) | §6 |
| [`stop_root`](../DFVS/Hierarchy.lean#L154-L157) · [statement](../DFVS/Hierarchy.lean#L154) · [proof](../DFVS/Hierarchy.lean#L155-L157) | §6 |
| [`stop_zero`](../DFVS/Hierarchy.lean#L159-L165) · [statement](../DFVS/Hierarchy.lean#L159) · [proof](../DFVS/Hierarchy.lean#L160-L165) | §6 |
| [`next_residue`](../DFVS/Hierarchy.lean#L167-L174) (private) · [statement](../DFVS/Hierarchy.lean#L167-L168) · [proof](../DFVS/Hierarchy.lean#L169-L174) | §6 |
| [`stop_length`](../DFVS/Hierarchy.lean#L176-L187) · [statement](../DFVS/Hierarchy.lean#L176) · [proof](../DFVS/Hierarchy.lean#L177-L187) | [branching L119](branching.tex#L119) |
| [`interval_unique`](../DFVS/Hierarchy.lean#L189-L212) · [statement](../DFVS/Hierarchy.lean#L189-L190) · [proof](../DFVS/Hierarchy.lean#L191-L212) | [branching L105](branching.tex#L105), [branching L111](branching.tex#L111) |
| [`interval_nested`](../DFVS/Hierarchy.lean#L214-L219) · [statement](../DFVS/Hierarchy.lean#L214-L215) · [proof](../DFVS/Hierarchy.lean#L216-L219) | [branching L105](branching.tex#L105), [branching L111](branching.tex#L111) |
| [`anchor`](../DFVS/Hierarchy.lean#L225-L226) | §6 |
| [`levelD`](../DFVS/Hierarchy.lean#L229-L230) | §6 |
| [`levelS`](../DFVS/Hierarchy.lean#L233-L234) | §6 |
| [`interval_sum`](../DFVS/Hierarchy.lean#L236-L253) · [statement](../DFVS/Hierarchy.lean#L236-L237) · [proof](../DFVS/Hierarchy.lean#L238-L253) | §6 |
| [`sum_levelD`](../DFVS/Hierarchy.lean#L255-L257) · [statement](../DFVS/Hierarchy.lean#L255-L256) · [proof](../DFVS/Hierarchy.lean#L257) | §6 |
| [`sum_levelS`](../DFVS/Hierarchy.lean#L259-L261) · [statement](../DFVS/Hierarchy.lean#L259-L260) · [proof](../DFVS/Hierarchy.lean#L261) | §6 |
| [`levelS_pos`](../DFVS/Hierarchy.lean#L263-L270) · [statement](../DFVS/Hierarchy.lean#L263-L264) · [proof](../DFVS/Hierarchy.lean#L265-L270) | [branching L199](branching.tex#L199) |
| [`anchor_zero`](../DFVS/Hierarchy.lean#L272-L274) · [statement](../DFVS/Hierarchy.lean#L272-L273) · [proof](../DFVS/Hierarchy.lean#L274) | §6 |
| [`anchor_antitone`](../DFVS/Hierarchy.lean#L276-L284) · [statement](../DFVS/Hierarchy.lean#L276) · [proof](../DFVS/Hierarchy.lean#L277-L284) | §6 |
| [`sum_div_tower`](../DFVS/Hierarchy.lean#L287-L297) · [statement](../DFVS/Hierarchy.lean#L287) · [proof](../DFVS/Hierarchy.lean#L288-L297) | [branching L168](branching.tex#L168) |
| [`sum_mod_period`](../DFVS/Hierarchy.lean#L300-L311) (private) · [statement](../DFVS/Hierarchy.lean#L300-L301) · [proof](../DFVS/Hierarchy.lean#L302-L311) | §6 |
| [`anchor_average`](../DFVS/Hierarchy.lean#L313-L320) · [statement](../DFVS/Hierarchy.lean#L313-L314) · [proof](../DFVS/Hierarchy.lean#L315-L320) | [branching L173](branching.tex#L173) |
| [`offsetCount`](../DFVS/Hierarchy.lean#L322) | §6 |
| [`offsetCount_pos`](../DFVS/Hierarchy.lean#L324) · [statement](../DFVS/Hierarchy.lean#L324) · [proof](../DFVS/Hierarchy.lean#L324) | §6 |
| [`offsetCount_lt`](../DFVS/Hierarchy.lean#L325-L329) · [statement](../DFVS/Hierarchy.lean#L325) · [proof](../DFVS/Hierarchy.lean#L326-L329) | §6 |
| [`anchorCost`](../DFVS/Hierarchy.lean#L331-L332) | §6 |
| [`offset_exists`](../DFVS/Hierarchy.lean#L334-L337) (private) · [statement](../DFVS/Hierarchy.lean#L334-L336) · [proof](../DFVS/Hierarchy.lean#L337) | §6 |
| [`offset`](../DFVS/Hierarchy.lean#L340) | [branching L147](branching.tex#L147) |
| [`offset_lt`](../DFVS/Hierarchy.lean#L342-L343) · [statement](../DFVS/Hierarchy.lean#L342) · [proof](../DFVS/Hierarchy.lean#L343) | §6 |
| [`anchorCost_le`](../DFVS/Hierarchy.lean#L345-L371) · [statement](../DFVS/Hierarchy.lean#L345-L346) · [proof](../DFVS/Hierarchy.lean#L347-L371) | [branching L151](branching.tex#L151), [branching L158](branching.tex#L158) |
| [`sum_anchor_le`](../DFVS/Hierarchy.lean#L373-L376) · [statement](../DFVS/Hierarchy.lean#L373-L374) · [proof](../DFVS/Hierarchy.lean#L375-L376) | [branching L151](branching.tex#L151), [branching L158](branching.tex#L158) |

### [Branching](../DFVS/Branching.lean)

| Lean declaration | Manuscript |
|---|---|
| [`block_growth`](../DFVS/Branching.lean#L16-L31) (private) · [statement](../DFVS/Branching.lean#L16-L17) · [proof](../DFVS/Branching.lean#L18-L31) | §6 |
| [`weighted_growth`](../DFVS/Branching.lean#L33-L42) (private) · [statement](../DFVS/Branching.lean#L33-L34) · [proof](../DFVS/Branching.lean#L35-L42) | §6 |
| [`twice_le_two_pow`](../DFVS/Branching.lean#L44-L49) (private) · [statement](../DFVS/Branching.lean#L44) · [proof](../DFVS/Branching.lean#L45-L49) | §6 |
| [`choose_weighted_aux`](../DFVS/Branching.lean#L52-L68) · [statement](../DFVS/Branching.lean#L52-L53) · [proof](../DFVS/Branching.lean#L54-L68) | [branching L226](branching.tex#L226), [branching L239](branching.tex#L239) |
| [`choose_weighted_le`](../DFVS/Branching.lean#L70-L72) · [statement](../DFVS/Branching.lean#L70-L71) · [proof](../DFVS/Branching.lean#L72) | §6 |
| [`sharp_log_factor`](../DFVS/Branching.lean#L76-L97) · [statement](../DFVS/Branching.lean#L76-L77) · [proof](../DFVS/Branching.lean#L78-L97) | §6 |
| [`sharp_factor_le`](../DFVS/Branching.lean#L100-L111) · [statement](../DFVS/Branching.lean#L100-L101) · [proof](../DFVS/Branching.lean#L102-L111) | [branching L226](branching.tex#L226), [branching L239](branching.tex#L239) |
| [`nestedProduct`](../DFVS/Branching.lean#L114-L115) | §6 |
| [`nestedProduct_le`](../DFVS/Branching.lean#L117-L123) · [statement](../DFVS/Branching.lean#L117-L118) · [proof](../DFVS/Branching.lean#L119-L123) | §6 |
| [`intervalFactor`](../DFVS/Branching.lean#L127-L129) | §6 |
| [`branchProduct`](../DFVS/Branching.lean#L132-L134) | §6 |
| [`selected_count_le`](../DFVS/Branching.lean#L138-L160) · [statement](../DFVS/Branching.lean#L138-L140) · [proof](../DFVS/Branching.lean#L141-L160) | [branching L308](branching.tex#L308) |
| [`partition_le`](../DFVS/Branching.lean#L163-L166) · [statement](../DFVS/Branching.lean#L163-L165) · [proof](../DFVS/Branching.lean#L166) | §6 |
| [`sum_div_le`](../DFVS/Branching.lean#L168-L174) (private) · [statement](../DFVS/Branching.lean#L168-L169) · [proof](../DFVS/Branching.lean#L170-L174) | §6 |
| [`intervalFactor_le`](../DFVS/Branching.lean#L180-L199) (private) · [statement](../DFVS/Branching.lean#L180-L185) · [proof](../DFVS/Branching.lean#L186-L199) | §6 |
| [`level_product_le`](../DFVS/Branching.lean#L201-L213) (private) · [statement](../DFVS/Branching.lean#L201-L205) · [proof](../DFVS/Branching.lean#L206-L213) | §6 |
| [`branchProduct_le`](../DFVS/Branching.lean#L215-L234) · [statement](../DFVS/Branching.lean#L215-L219) · [proof](../DFVS/Branching.lean#L220-L234) | §6 |
| [`total_branching_le`](../DFVS/Branching.lean#L237-L246) · [statement](../DFVS/Branching.lean#L237-L242) · [proof](../DFVS/Branching.lean#L243-L246) | §6 |
| [`coarse_branching_le`](../DFVS/Branching.lean#L249-L261) · [statement](../DFVS/Branching.lean#L249-L254) · [proof](../DFVS/Branching.lean#L255-L261) | §6 |
| [`sharp_branching_le`](../DFVS/Branching.lean#L264-L274) · [statement](../DFVS/Branching.lean#L264-L269) · [proof](../DFVS/Branching.lean#L270-L274) | §6 |

### [Profile](../DFVS/Profile.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Profile.mk`](../DFVS/Profile.lean#L14) | §6 |
| [`Profile.mk.noConfusion`](../DFVS/Profile.lean#L14) | §6 |
| [`Profile`](../DFVS/Profile.lean#L14-L22) | [branching L20](branching.tex#L20) |
| [`Profile.casesOn`](../DFVS/Profile.lean#L14-L22) | §6 |
| [`Profile.noConfusion`](../DFVS/Profile.lean#L14-L22) | §6 |
| [`Profile.rec`](../DFVS/Profile.lean#L14-L22) | §6 |
| [`Profile.recOn`](../DFVS/Profile.lean#L14-L22) | §6 |
| [`Profile.H`](../DFVS/Profile.lean#L15) | §6 |
| [`Profile.w`](../DFVS/Profile.lean#L16) | §6 |
| [`Profile.z`](../DFVS/Profile.lean#L17) | §6 |
| [`Profile.ht`](../DFVS/Profile.lean#L18) | §6 |
| [`Profile.pos`](../DFVS/Profile.lean#L19) | §6 |
| [`Profile.sw`](../DFVS/Profile.lean#L20) | §6 |
| [`Profile.sz`](../DFVS/Profile.lean#L21) | §6 |
| [`Profile.pad`](../DFVS/Profile.lean#L22) | §6 |
| [`upto_succ`](../DFVS/Profile.lean#L26-L32) · [statement](../DFVS/Profile.lean#L26-L27) · [proof](../DFVS/Profile.lean#L28-L32) | §6 |
| [`Profile.bars`](../DFVS/Profile.lean#L36) | §6 |
| [`Profile.bars_strict`](../DFVS/Profile.lean#L38-L47) (private) · [statement](../DFVS/Profile.lean#L38-L39) · [proof](../DFVS/Profile.lean#L40-L47) | §6 |
| [`Profile.bars_card`](../DFVS/Profile.lean#L49-L54) (private) · [statement](../DFVS/Profile.lean#L49-L50) · [proof](../DFVS/Profile.lean#L51-L54) | §6 |
| [`Profile.bars_inj`](../DFVS/Profile.lean#L56-L72) (private) · [statement](../DFVS/Profile.lean#L56-L58) · [proof](../DFVS/Profile.lean#L59-L72) | §6 |
| [`Profile.bars_sub`](../DFVS/Profile.lean#L74-L81) (private) · [statement](../DFVS/Profile.lean#L74-L75) · [proof](../DFVS/Profile.lean#L76-L81) | §6 |
| [`Profile.code`](../DFVS/Profile.lean#L83-L89) | §6 |
| [`Profile.code_inj`](../DFVS/Profile.lean#L91-L109) · [statement](../DFVS/Profile.lean#L91) · [proof](../DFVS/Profile.lean#L92-L109) | [branching L45](branching.tex#L45) |
| [`Profile.instFintype`](../DFVS/Profile.lean#L111) | §6 |
| [`Profile.card_le`](../DFVS/Profile.lean#L113-L117) · [statement](../DFVS/Profile.lean#L113) · [proof](../DFVS/Profile.lean#L114-L117) | [branching L31](branching.tex#L31), [branching L35](branching.tex#L35) |
| [`Profile.r`](../DFVS/Profile.lean#L119) | §6 |
| [`Sweep.width`](../DFVS/Profile.lean#L127) | §6 |
| [`Sweep.deletedSize`](../DFVS/Profile.lean#L129-L130) | §6 |
| [`Sweep.deletion_sum`](../DFVS/Profile.lean#L132-L143) · [statement](../DFVS/Profile.lean#L132-L133) · [proof](../DFVS/Profile.lean#L134-L143) | [branching L59](branching.tex#L59) |
| [`Sweep.width_sum`](../DFVS/Profile.lean#L145-L148) · [statement](../DFVS/Profile.lean#L145) · [proof](../DFVS/Profile.lean#L146-L148) | §6 |
| [`Sweep.profile`](../DFVS/Profile.lean#L151-L168) | [branching L49](branching.tex#L49) |
| [`Sweep.sparse`](../DFVS/Profile.lean#L171) | §6 |
| [`Sweep.sparse_zero`](../DFVS/Profile.lean#L173-L174) · [statement](../DFVS/Profile.lean#L173) · [proof](../DFVS/Profile.lean#L174) | §6 |
| [`Sweep.sparse_anti`](../DFVS/Profile.lean#L176-L181) · [statement](../DFVS/Profile.lean#L176) · [proof](../DFVS/Profile.lean#L177-L181) | §6 |
| [`Sweep.sparse_count`](../DFVS/Profile.lean#L183-L191) · [statement](../DFVS/Profile.lean#L183-L185) · [proof](../DFVS/Profile.lean#L186-L191) | [branching L209](branching.tex#L209) |
| [`Sweep.sparse_card`](../DFVS/Profile.lean#L193-L199) · [statement](../DFVS/Profile.lean#L193) · [proof](../DFVS/Profile.lean#L194-L199) | §6 |

### [Choices](../DFVS/Choices.lean)

| Lean declaration | Manuscript |
|---|---|
| [`cap`](../DFVS/Choices.lean#L14) | [branching L220](branching.tex#L220) |
| [`Profile.count`](../DFVS/Choices.lean#L20) | §6 |
| [`Profile.sizeAt`](../DFVS/Choices.lean#L21) | §6 |
| [`Profile.budgetAt`](../DFVS/Choices.lean#L22) | §6 |
| [`Profile.optionsAt`](../DFVS/Choices.lean#L23) | §6 |
| [`Profile.Masks`](../DFVS/Choices.lean#L25) | §6 |
| [`Profile.Cuts`](../DFVS/Choices.lean#L26) | §6 |
| [`Profile.Split`](../DFVS/Choices.lean#L27-L28) | §6 |
| [`Profile.Plan`](../DFVS/Choices.lean#L29) | §6 |
| [`Profile.Ticket`](../DFVS/Choices.lean#L30) | [branching L279](branching.tex#L279), [ram L280](ram.tex#L280) |
| [`Profile.masks_card`](../DFVS/Choices.lean#L32-L39) · [statement](../DFVS/Choices.lean#L32) · [proof](../DFVS/Choices.lean#L33-L39) | §6 |
| [`Profile.split_card`](../DFVS/Choices.lean#L41-L45) · [statement](../DFVS/Choices.lean#L41-L42) · [proof](../DFVS/Choices.lean#L43-L45) | §6 |
| [`Profile.ticket_card`](../DFVS/Choices.lean#L47-L63) · [statement](../DFVS/Choices.lean#L47-L48) · [proof](../DFVS/Choices.lean#L49-L63) | [branching L315](branching.tex#L315) |
| [`Profile.ticket_bound`](../DFVS/Choices.lean#L65-L68) · [statement](../DFVS/Choices.lean#L65-L66) · [proof](../DFVS/Choices.lean#L67-L68) | §6 |
| [`Profile.ticket_coarse`](../DFVS/Choices.lean#L70-L73) · [statement](../DFVS/Choices.lean#L70-L71) · [proof](../DFVS/Choices.lean#L72-L73) | §6 |
| [`Branch`](../DFVS/Choices.lean#L77) | [branching L323](branching.tex#L323) |
| [`branch_card_le`](../DFVS/Choices.lean#L79-L89) · [statement](../DFVS/Choices.lean#L79-L80) · [proof](../DFVS/Choices.lean#L81-L89) | §6 |
| [`branches_sharp`](../DFVS/Choices.lean#L91-L93) · [statement](../DFVS/Choices.lean#L91-L92) · [proof](../DFVS/Choices.lean#L93) | [branching L326](branching.tex#L326), [branching L333](branching.tex#L333) |
| [`branches_coarse`](../DFVS/Choices.lean#L95-L97) · [statement](../DFVS/Choices.lean#L95-L96) · [proof](../DFVS/Choices.lean#L97) | [branching L326](branching.tex#L326), [branching L333](branching.tex#L333) |
| [`orderOf`](../DFVS/Choices.lean#L100-L101) | [algorithm L15](algorithm.tex#L15) |
| [`pick`](../DFVS/Choices.lean#L103-L104) | §6 |
| [`pick_exists`](../DFVS/Choices.lean#L106-L112) · [statement](../DFVS/Choices.lean#L106-L107) · [proof](../DFVS/Choices.lean#L108-L112) | [algorithm L20](algorithm.tex#L20) |
| [`part`](../DFVS/Choices.lean#L116-L120) | §6 |
| [`part_exists`](../DFVS/Choices.lean#L122-L137) · [statement](../DFVS/Choices.lean#L122-L124) · [proof](../DFVS/Choices.lean#L125-L137) | [algorithm L76](algorithm.tex#L76) |

## [7. Disjoint compression by interval traversal](algorithm.tex)

### [Traversal](../DFVS/Traversal.lean)

| Lean declaration | Manuscript |
|---|---|
| [`locate`](../DFVS/Traversal.lean#L13-L20) | [algorithm L87](algorithm.tex#L87), [conclusion L213](conclusion.tex#L213) |
| [`locate_max`](../DFVS/Traversal.lean#L22-L61) (private) · [statement](../DFVS/Traversal.lean#L22-L24) · [proof](../DFVS/Traversal.lean#L25-L61) | [algorithm L97](algorithm.tex#L97) |
| [`locate_spec`](../DFVS/Traversal.lean#L63-L71) · [statement](../DFVS/Traversal.lean#L63-L64) · [proof](../DFVS/Traversal.lean#L65-L71) | [algorithm L97](algorithm.tex#L97) |
| [`walk`](../DFVS/Traversal.lean#L73-L79) | [algorithm L85](algorithm.tex#L85) |
| [`walk_correct`](../DFVS/Traversal.lean#L81-L109) · [statement](../DFVS/Traversal.lean#L81-L86) · [proof](../DFVS/Traversal.lean#L87-L109) | [algorithm L100](algorithm.tex#L100), [algorithm L106](algorithm.tex#L106) |
| [`Profile.masks`](../DFVS/Traversal.lean#L116-L121) | [algorithm L26](algorithm.tex#L26), [algorithm L377](algorithm.tex#L377) |
| [`Profile.St`](../DFVS/Traversal.lean#L123) | §7 |
| [`Profile.leaf`](../DFVS/Traversal.lean#L127-L132) | §7 |
| [`Sweep.state`](../DFVS/Traversal.lean#L140) | §7 |
| [`Sweep.masks_exist`](../DFVS/Traversal.lean#L142-L162) · [statement](../DFVS/Traversal.lean#L142-L143) · [proof](../DFVS/Traversal.lean#L144-L162) | [algorithm L166](algorithm.tex#L166) |
| [`Sweep.cuts_exist`](../DFVS/Traversal.lean#L164-L186) · [statement](../DFVS/Traversal.lean#L164-L165) · [proof](../DFVS/Traversal.lean#L166-L186) | [algorithm L174](algorithm.tex#L174) |

### [Algorithm](../DFVS/Algorithm.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Profile.select`](../DFVS/Algorithm.lean#L21-L25) | [algorithm L64](algorithm.tex#L64) |
| [`Profile.solve`](../DFVS/Algorithm.lean#L27-L37) | [algorithm L31](algorithm.tex#L31), [guide L34](guide.tex#L34) |
| [`Profile.run`](../DFVS/Algorithm.lean#L39-L40) | [algorithm L121](algorithm.tex#L121), [algorithm L365](algorithm.tex#L365) |
| [`Sweep.Needed`](../DFVS/Algorithm.lean#L47) | [algorithm L142](algorithm.tex#L142) |
| [`Sweep.GoodSplit`](../DFVS/Algorithm.lean#L49-L54) | §7 |
| [`Sweep.split_exists`](../DFVS/Algorithm.lean#L56-L116) · [statement](../DFVS/Algorithm.lean#L56-L57) · [proof](../DFVS/Algorithm.lean#L58-L116) | [algorithm L202](algorithm.tex#L202) |
| [`Sweep.Faithful.mk`](../DFVS/Algorithm.lean#L118) | §7 |
| [`Sweep.Faithful`](../DFVS/Algorithm.lean#L118-L122) | §7 |
| [`Sweep.Faithful.casesOn`](../DFVS/Algorithm.lean#L118-L122) | §7 |
| [`Sweep.Faithful.rec`](../DFVS/Algorithm.lean#L118-L122) | §7 |
| [`Sweep.Faithful.recOn`](../DFVS/Algorithm.lean#L118-L122) | §7 |
| [`Sweep.Faithful.masks`](../DFVS/Algorithm.lean#L119) | §7 |
| [`Sweep.Faithful.cuts`](../DFVS/Algorithm.lean#L120) | §7 |
| [`Sweep.Faithful.splits`](../DFVS/Algorithm.lean#L122) | §7 |
| [`Sweep.faithful_exists`](../DFVS/Algorithm.lean#L124-L128) · [statement](../DFVS/Algorithm.lean#L124) · [proof](../DFVS/Algorithm.lean#L125-L128) | [algorithm L148](algorithm.tex#L148), [algorithm L160](algorithm.tex#L160) |
| [`Sweep.solve_correct`](../DFVS/Algorithm.lean#L131-L149) · [statement](../DFVS/Algorithm.lean#L131-L134) · [proof](../DFVS/Algorithm.lean#L135-L149) | [algorithm L208](algorithm.tex#L208), [algorithm L215](algorithm.tex#L215) |
| [`Sweep.run_correct`](../DFVS/Algorithm.lean#L151-L174) · [statement](../DFVS/Algorithm.lean#L151) · [proof](../DFVS/Algorithm.lean#L152-L174) | [algorithm L208](algorithm.tex#L208), [algorithm L215](algorithm.tex#L215), [guide L34](guide.tex#L34) |
| [`output`](../DFVS/Algorithm.lean#L178-L179) | §7 |
| [`accept`](../DFVS/Algorithm.lean#L181-L182) | [ram L129](ram.tex#L129), [ram L135](ram.tex#L135) |
| [`decideAccept`](../DFVS/Algorithm.lean#L185-L188) | [algorithm L128](algorithm.tex#L128) |
| [`results`](../DFVS/Algorithm.lean#L190-L192) | [algorithm L231](algorithm.tex#L231) |
| [`results_sound`](../DFVS/Algorithm.lean#L194-L197) · [statement](../DFVS/Algorithm.lean#L194-L195) · [proof](../DFVS/Algorithm.lean#L196-L197) | §7 |
| [`results_complete`](../DFVS/Algorithm.lean#L199-L205) · [statement](../DFVS/Algorithm.lean#L199-L201) · [proof](../DFVS/Algorithm.lean#L202-L205) | §7 |
| [`disjointSolver`](../DFVS/Algorithm.lean#L209-L211) | [algorithm L132](algorithm.tex#L132), [algorithm L450](algorithm.tex#L450) |
| [`disjoint_correct`](../DFVS/Algorithm.lean#L213-L227) · [statement](../DFVS/Algorithm.lean#L213) · [proof](../DFVS/Algorithm.lean#L214-L227) | [algorithm L234](algorithm.tex#L234), [conclusion L52](conclusion.tex#L52), [guide L34](guide.tex#L34) |

### [Meter](../DFVS/Meter.lean)

| Lean declaration | Manuscript |
|---|---|
| [`walk_meter`](../DFVS/Meter.lean#L13-L47) · [statement](../DFVS/Meter.lean#L13-L20) · [proof](../DFVS/Meter.lean#L21-L47) | [algorithm L348](algorithm.tex#L348) |
| [`Profile.Cost`](../DFVS/Meter.lean#L53) | §7 |
| [`Profile.metered`](../DFVS/Meter.lean#L55-L65) | §7 |
| [`Profile.Bounded`](../DFVS/Meter.lean#L67-L68) | §7 |
| [`Profile.metered_spec`](../DFVS/Meter.lean#L70-L95) · [statement](../DFVS/Meter.lean#L70-L73) · [proof](../DFVS/Meter.lean#L74-L95) | [algorithm L324](algorithm.tex#L324), [algorithm L333](algorithm.tex#L333) |

### [Accounting](../DFVS/Accounting.lean)

| Lean declaration | Manuscript |
|---|---|
| [`scans`](../DFVS/Accounting.lean#L17-L19) | [algorithm L246](algorithm.tex#L246) |
| [`scans_le`](../DFVS/Accounting.lean#L21-L57) · [statement](../DFVS/Accounting.lean#L21-L22) · [proof](../DFVS/Accounting.lean#L23-L57) | [algorithm L302](algorithm.tex#L302) |
| [`Profile.allowance`](../DFVS/Accounting.lean#L62) | §7 |
| [`Profile.tariff`](../DFVS/Accounting.lean#L66-L73) | [algorithm L305](algorithm.tex#L305) |
| [`Profile.tariff_le`](../DFVS/Accounting.lean#L75-L100) · [statement](../DFVS/Accounting.lean#L75-L76) · [proof](../DFVS/Accounting.lean#L77-L100) | [algorithm L288](algorithm.tex#L288), [algorithm L293](algorithm.tex#L293) |
| [`Profile.execute`](../DFVS/Accounting.lean#L104-L106) | [algorithm L357](algorithm.tex#L357), [algorithm L396](algorithm.tex#L396) |
| [`Profile.execute_spec`](../DFVS/Accounting.lean#L108-L130) · [statement](../DFVS/Accounting.lean#L108-L110) · [proof](../DFVS/Accounting.lean#L111-L130) | [algorithm L366](algorithm.tex#L366), [compression L181](compression.tex#L181) |
| [`totalWork`](../DFVS/Accounting.lean#L134-L135) | [algorithm L398](algorithm.tex#L398), [algorithm L457](algorithm.tex#L457) |
| [`totalWork_le`](../DFVS/Accounting.lean#L137-L153) · [statement](../DFVS/Accounting.lean#L137-L139) · [proof](../DFVS/Accounting.lean#L140-L153) | §7 |

### [Visits](../DFVS/Visits.lean)

| Lean declaration | Manuscript |
|---|---|
| [`cutVisits`](../DFVS/Visits.lean#L11-L18) | §7 |
| [`cutVisits_le`](../DFVS/Visits.lean#L20-L45) · [statement](../DFVS/Visits.lean#L20-L22) · [proof](../DFVS/Visits.lean#L23-L45) | [algorithm L283](algorithm.tex#L283) |
| [`family_inputs`](../DFVS/Visits.lean#L47-L62) · [statement](../DFVS/Visits.lean#L47-L49) · [proof](../DFVS/Visits.lean#L50-L62) | [algorithm L273](algorithm.tex#L273) |
| [`treeCharge`](../DFVS/Visits.lean#L77-L82) | [algorithm L246](algorithm.tex#L246), [ramreach L130](ramreach.tex#L130) |
| [`activeVisits`](../DFVS/Visits.lean#L84-L87) | §7 |
| [`activeVisits_eq`](../DFVS/Visits.lean#L89-L93) · [statement](../DFVS/Visits.lean#L89-L90) · [proof](../DFVS/Visits.lean#L91-L93) | §7 |
| [`activeVisits_le`](../DFVS/Visits.lean#L95-L102) · [statement](../DFVS/Visits.lean#L95-L98) · [proof](../DFVS/Visits.lean#L99-L102) | [algorithm L283](algorithm.tex#L283) |
| [`measuredSides`](../DFVS/Visits.lean#L106-L109) | [algorithm L253](algorithm.tex#L253), [ramreach L110](ramreach.tex#L110) |
| [`measuredSides_eq`](../DFVS/Visits.lean#L111-L116) · [statement](../DFVS/Visits.lean#L111-L113) · [proof](../DFVS/Visits.lean#L114-L116) | [flow L255](flow.tex#L255), [ramreach L129](ramreach.tex#L129) |
| [`measuredFilter`](../DFVS/Visits.lean#L118-L120) | [algorithm L412](algorithm.tex#L412), [guide L118](guide.tex#L118) |
| [`measuredFilter_eq`](../DFVS/Visits.lean#L122-L127) · [statement](../DFVS/Visits.lean#L122-L124) · [proof](../DFVS/Visits.lean#L125-L127) | [algorithm L416](algorithm.tex#L416) |
| [`measuredCandidate`](../DFVS/Visits.lean#L129-L133) | [algorithm L414](algorithm.tex#L414), [guide L117](guide.tex#L117) |
| [`measuredCandidate_eq`](../DFVS/Visits.lean#L135-L140) · [statement](../DFVS/Visits.lean#L135-L138) · [proof](../DFVS/Visits.lean#L139-L140) | [algorithm L416](algorithm.tex#L416) |
| [`walk_compare`](../DFVS/Visits.lean#L144-L158) · [statement](../DFVS/Visits.lean#L144-L150) · [proof](../DFVS/Visits.lean#L151-L158) | [algorithm L430](algorithm.tex#L430) |
| [`Profile.metered_compare`](../DFVS/Visits.lean#L165-L189) · [statement](../DFVS/Visits.lean#L165-L170) · [proof](../DFVS/Visits.lean#L171-L189) | [algorithm L430](algorithm.tex#L430) |
| [`Profile.visitTariff`](../DFVS/Visits.lean#L194-L200) | [algorithm L419](algorithm.tex#L419) |
| [`Profile.visitTariff_le`](../DFVS/Visits.lean#L202-L214) · [statement](../DFVS/Visits.lean#L202-L205) · [proof](../DFVS/Visits.lean#L206-L214) | [algorithm L427](algorithm.tex#L427) |
| [`Profile.selectVisits`](../DFVS/Visits.lean#L218-L224) | §7 |
| [`Profile.selectVisits_eq`](../DFVS/Visits.lean#L226-L231) · [statement](../DFVS/Visits.lean#L226-L230) · [proof](../DFVS/Visits.lean#L231) | §7 |
| [`Profile.maskInputs`](../DFVS/Visits.lean#L235-L236) | §7 |
| [`Profile.MaskState.mk`](../DFVS/Visits.lean#L240) | §7 |
| [`Profile.MaskState.mk.noConfusion`](../DFVS/Visits.lean#L240) | §7 |
| [`Profile.MaskState`](../DFVS/Visits.lean#L240-L243) | §7 |
| [`Profile.MaskState.casesOn`](../DFVS/Visits.lean#L240-L243) | §7 |
| [`Profile.MaskState.noConfusion`](../DFVS/Visits.lean#L240-L243) | §7 |
| [`Profile.MaskState.rec`](../DFVS/Visits.lean#L240-L243) | §7 |
| [`Profile.MaskState.recOn`](../DFVS/Visits.lean#L240-L243) | §7 |
| [`Profile.MaskState.data`](../DFVS/Visits.lean#L241) | §7 |
| [`Profile.MaskState.last`](../DFVS/Visits.lean#L242) | §7 |
| [`Profile.MaskState.inputs`](../DFVS/Visits.lean#L243) | §7 |
| [`Profile.maskPrefix`](../DFVS/Visits.lean#L247-L255) | §7 |
| [`Profile.maskPrefix_spec`](../DFVS/Visits.lean#L258-L276) · [statement](../DFVS/Visits.lean#L258-L263) · [proof](../DFVS/Visits.lean#L264-L276) | [algorithm L376](algorithm.tex#L376) |
| [`Profile.maskTable`](../DFVS/Visits.lean#L280-L282) | [algorithm L370](algorithm.tex#L370) |
| [`Profile.maskTable_eq`](../DFVS/Visits.lean#L285-L297) · [statement](../DFVS/Visits.lean#L285-L286) · [proof](../DFVS/Visits.lean#L287-L297) | [algorithm L382](algorithm.tex#L382) |
| [`Profile.runVisitsWith`](../DFVS/Visits.lean#L303-L325) | [guide L115](guide.tex#L115) |
| [`Profile.runVisitsWith_eq`](../DFVS/Visits.lean#L327-L336) · [statement](../DFVS/Visits.lean#L327-L329) · [proof](../DFVS/Visits.lean#L330-L336) | [algorithm L419](algorithm.tex#L419) |
| [`Profile.prepareVisits`](../DFVS/Visits.lean#L339-L342) | [algorithm L370](algorithm.tex#L370), [guide L114](guide.tex#L114) |
| [`Profile.runVisits`](../DFVS/Visits.lean#L344) | §7 |
| [`Profile.runVisits_eq`](../DFVS/Visits.lean#L346-L349) · [statement](../DFVS/Visits.lean#L346-L348) · [proof](../DFVS/Visits.lean#L349) | [algorithm L420](algorithm.tex#L420) |
| [`Profile.masks_subset`](../DFVS/Visits.lean#L352-L365) · [statement](../DFVS/Visits.lean#L352) · [proof](../DFVS/Visits.lean#L353-L365) | §7 |
| [`Profile.maskInputs_le`](../DFVS/Visits.lean#L368-L381) · [statement](../DFVS/Visits.lean#L368-L369) · [proof](../DFVS/Visits.lean#L370-L381) | [algorithm L404](algorithm.tex#L404) |
| [`Profile.setupVisits`](../DFVS/Visits.lean#L387-L388) | §7 |
| [`Profile.prepareVisits_eq`](../DFVS/Visits.lean#L390-L393) · [statement](../DFVS/Visits.lean#L390-L391) · [proof](../DFVS/Visits.lean#L392-L393) | [algorithm L421](algorithm.tex#L421) |
| [`Profile.setupVisits_le`](../DFVS/Visits.lean#L396-L408) · [statement](../DFVS/Visits.lean#L396-L398) · [proof](../DFVS/Visits.lean#L399-L408) | §7 |
| [`Profile.setup_cycle_le`](../DFVS/Visits.lean#L411-L414) · [statement](../DFVS/Visits.lean#L411-L413) · [proof](../DFVS/Visits.lean#L414) | [algorithm L410](algorithm.tex#L410) |
| [`Profile.executeVisits`](../DFVS/Visits.lean#L419-L422) | [algorithm L395](algorithm.tex#L395), [guide L114](guide.tex#L114), [ram L176](ram.tex#L176) |
| [`Profile.executeVisits_spec`](../DFVS/Visits.lean#L426-L440) · [statement](../DFVS/Visits.lean#L426-L430) · [proof](../DFVS/Visits.lean#L431-L440) | [algorithm L394](algorithm.tex#L394), [algorithm L401](algorithm.tex#L401), [compression L180](compression.tex#L180) |
| [`totalVisits`](../DFVS/Visits.lean#L444-L445) | [algorithm L398](algorithm.tex#L398), [algorithm L454](algorithm.tex#L454) |
| [`totalVisits_le`](../DFVS/Visits.lean#L447-L452) · [statement](../DFVS/Visits.lean#L447-L448) · [proof](../DFVS/Visits.lean#L449-L452) | [algorithm L394](algorithm.tex#L394), [algorithm L401](algorithm.tex#L401) |
| [`scaled_totalWork_le`](../DFVS/Visits.lean#L456-L472) · [statement](../DFVS/Visits.lean#L456-L458) · [proof](../DFVS/Visits.lean#L459-L472) | [algorithm L466](algorithm.tex#L466) |
| [`totalVisits_bound`](../DFVS/Visits.lean#L474-L479) · [statement](../DFVS/Visits.lean#L474-L476) · [proof](../DFVS/Visits.lean#L477-L479) | [algorithm L467](algorithm.tex#L467), [compression L201](compression.tex#L201), [guide L36](guide.tex#L36) |

## [8. Minimum compression and transfer to arc deletion](compression.tex)

### [Compression](../DFVS/Compression.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Compression.remove`](../DFVS/Compression.lean#L19-L20) | §8 |
| [`Compression.pos_remove`](../DFVS/Compression.lean#L26-L37) · [statement](../DFVS/Compression.lean#L26-L27) · [proof](../DFVS/Compression.lean#L28-L37) | §8 |
| [`Compression.fvs_remove`](../DFVS/Compression.lean#L39-L40) · [statement](../DFVS/Compression.lean#L39) · [proof](../DFVS/Compression.lean#L40) | [compression L23](compression.tex#L23) |
| [`Compression.reduced_known`](../DFVS/Compression.lean#L42-L44) · [statement](../DFVS/Compression.lean#L42-L43) · [proof](../DFVS/Compression.lean#L44) | §8 |
| [`Compression.intersection_iff`](../DFVS/Compression.lean#L47-L63) · [statement](../DFVS/Compression.lean#L47-L50) · [proof](../DFVS/Compression.lean#L51-L63) | [compression L33](compression.tex#L33), [compression L43](compression.tex#L43) |
| [`Compression.loop_forced`](../DFVS/Compression.lean#L66-L68) · [statement](../DFVS/Compression.lean#L66) · [proof](../DFVS/Compression.lean#L67-L68) | [conclusion L165](conclusion.tex#L165) |
| [`Compression.preprocess`](../DFVS/Compression.lean#L70-L81) · [statement](../DFVS/Compression.lean#L70-L72) · [proof](../DFVS/Compression.lean#L73-L81) | [compression L29](compression.tex#L29) |
| [`Compression.Run.mk`](../DFVS/Compression.lean#L86) | §8 |
| [`Compression.Run.mk.noConfusion`](../DFVS/Compression.lean#L86) | §8 |
| [`Compression.Run`](../DFVS/Compression.lean#L86-L88) | [main L127](main.tex#L127) |
| [`Compression.Run.casesOn`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.noConfusion`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.rec`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.recOn`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.out`](../DFVS/Compression.lean#L87) | §8 |
| [`Compression.Run.work`](../DFVS/Compression.lean#L88) | §8 |
| [`Compression.Solver`](../DFVS/Compression.lean#L90) | §8 |
| [`Compression.DisjointCorrect`](../DFVS/Compression.lean#L93-L96) | §8 |
| [`Compression.Correct`](../DFVS/Compression.lean#L98-L100) | §8 |
| [`Compression.Minimum`](../DFVS/Compression.lean#L102-L103) | [main L127](main.tex#L127) |
| [`Compression.first`](../DFVS/Compression.lean#L106-L114) (private) | §8 |
| [`Compression.first_some`](../DFVS/Compression.lean#L116-L127) (private) · [statement](../DFVS/Compression.lean#L116-L117) · [proof](../DFVS/Compression.lean#L118-L127) | §8 |
| [`Compression.first_none`](../DFVS/Compression.lean#L129-L140) (private) · [statement](../DFVS/Compression.lean#L129-L130) · [proof](../DFVS/Compression.lean#L131-L140) | §8 |
| [`Compression.first_bound`](../DFVS/Compression.lean#L142-L149) (private) · [statement](../DFVS/Compression.lean#L142-L143) · [proof](../DFVS/Compression.lean#L144-L149) | §8 |
| [`Compression.guesses`](../DFVS/Compression.lean#L156-L157) | §8 |
| [`Compression.guesses_length`](../DFVS/Compression.lean#L159-L160) · [statement](../DFVS/Compression.lean#L159) · [proof](../DFVS/Compression.lean#L160) | §8 |
| [`Compression.mem_guesses`](../DFVS/Compression.lean#L162-L172) · [statement](../DFVS/Compression.lean#L162) · [proof](../DFVS/Compression.lean#L163-L172) | §8 |
| [`Compression.branch`](../DFVS/Compression.lean#L176-L181) | §8 |
| [`Compression.compress`](../DFVS/Compression.lean#L183-L184) | [compression L54](compression.tex#L54) |
| [`Compression.compress_bound`](../DFVS/Compression.lean#L186-L194) · [statement](../DFVS/Compression.lean#L186-L187) · [proof](../DFVS/Compression.lean#L188-L194) | §8 |
| [`Compression.compress_correct`](../DFVS/Compression.lean#L196-L225) · [statement](../DFVS/Compression.lean#L196-L197) · [proof](../DFVS/Compression.lean#L198-L225) | [compression L61](compression.tex#L61) |
| [`Compression.restore`](../DFVS/Compression.lean#L229-L232) (private) | §8 |
| [`Compression.restore_correct`](../DFVS/Compression.lean#L234-L246) (private) · [statement](../DFVS/Compression.lean#L234-L235) · [proof](../DFVS/Compression.lean#L236-L246) | §8 |
| [`Compression.restore_bound`](../DFVS/Compression.lean#L248-L254) (private) · [statement](../DFVS/Compression.lean#L248-L249) · [proof](../DFVS/Compression.lean#L250-L254) | §8 |
| [`Compression.insertAll`](../DFVS/Compression.lean#L258-L266) | §8 |
| [`Compression.insertAll_correct`](../DFVS/Compression.lean#L268-L289) · [statement](../DFVS/Compression.lean#L268-L269) · [proof](../DFVS/Compression.lean#L270-L289) | [compression L85](compression.tex#L85) |
| [`Compression.insertAll_bound`](../DFVS/Compression.lean#L293-L308) · [statement](../DFVS/Compression.lean#L293-L295) · [proof](../DFVS/Compression.lean#L296-L308) | [compression L75](compression.tex#L75), [compression L83](compression.tex#L83) |
| [`Compression.least`](../DFVS/Compression.lean#L311-L320) | §8 |
| [`Compression.least_correct`](../DFVS/Compression.lean#L324-L342) · [statement](../DFVS/Compression.lean#L324-L325) · [proof](../DFVS/Compression.lean#L326-L342) | [compression L97](compression.tex#L97) |
| [`Compression.least_bound`](../DFVS/Compression.lean#L344-L359) · [statement](../DFVS/Compression.lean#L344-L346) · [proof](../DFVS/Compression.lean#L347-L359) | §8 |
| [`Compression.minimum`](../DFVS/Compression.lean#L363-L365) | §8 |
| [`Compression.minimum_correct`](../DFVS/Compression.lean#L367-L380) · [statement](../DFVS/Compression.lean#L367-L368) · [proof](../DFVS/Compression.lean#L369-L380) | [compression L75](compression.tex#L75), [compression L83](compression.tex#L83) |
| [`Compression.minimum_bound`](../DFVS/Compression.lean#L382-L389) · [statement](../DFVS/Compression.lean#L382-L384) · [proof](../DFVS/Compression.lean#L385-L389) | §8 |
| [`Compression.solve_all`](../DFVS/Compression.lean#L393-L395) · [statement](../DFVS/Compression.lean#L393-L394) · [proof](../DFVS/Compression.lean#L395) | §8 |

### [Lift](../DFVS/Lift.lean)

| Lean declaration | Manuscript |
|---|---|
| [`steps`](../DFVS/Lift.lean#L18-L19) | §8 |
| [`steps_le`](../DFVS/Lift.lean#L21-L33) · [statement](../DFVS/Lift.lean#L21) · [proof](../DFVS/Lift.lean#L22-L33) | §8 |
| [`steps_exp_le`](../DFVS/Lift.lean#L35-L37) · [statement](../DFVS/Lift.lean#L35) · [proof](../DFVS/Lift.lean#L36-L37) | [algorithm L405](algorithm.tex#L405) |
| [`disjointTime`](../DFVS/Lift.lean#L40-L41) | §8 |
| [`branch_time_le`](../DFVS/Lift.lean#L45-L52) · [statement](../DFVS/Lift.lean#L45-L48) · [proof](../DFVS/Lift.lean#L49-L52) | [compression L132](compression.tex#L132) |
| [`psi`](../DFVS/Lift.lean#L55-L56) | §8 |
| [`psi_ge`](../DFVS/Lift.lean#L58-L61) · [statement](../DFVS/Lift.lean#L58) · [proof](../DFVS/Lift.lean#L59-L61) | §8 |
| [`psi_doubles`](../DFVS/Lift.lean#L63-L70) · [statement](../DFVS/Lift.lean#L63) · [proof](../DFVS/Lift.lean#L64-L70) | §8 |
| [`compression_time_le`](../DFVS/Lift.lean#L73-L85) · [statement](../DFVS/Lift.lean#L73-L74) · [proof](../DFVS/Lift.lean#L75-L85) | [compression L147](compression.tex#L147) |
| [`psi_sum`](../DFVS/Lift.lean#L88-L95) · [statement](../DFVS/Lift.lean#L88-L89) · [proof](../DFVS/Lift.lean#L90-L95) | [compression L150](compression.tex#L150) |
| [`arbitrary_compression_time_le`](../DFVS/Lift.lean#L97-L100) · [statement](../DFVS/Lift.lean#L97-L98) · [proof](../DFVS/Lift.lean#L99-L100) | §8 |
| [`fullTime`](../DFVS/Lift.lean#L103-L104) | §8 |
| [`lrs_time_le`](../DFVS/Lift.lean#L107-L114) · [statement](../DFVS/Lift.lean#L107-L108) · [proof](../DFVS/Lift.lean#L109-L114) | [compression L283](compression.tex#L283), [conclusion L83](conclusion.tex#L83) |
| [`arc_size_le`](../DFVS/Lift.lean#L116-L121) · [statement](../DFVS/Lift.lean#L116-L117) · [proof](../DFVS/Lift.lean#L118-L121) | §8 |
| [`arc_time_le`](../DFVS/Lift.lean#L125-L133) · [statement](../DFVS/Lift.lean#L125-L126) · [proof](../DFVS/Lift.lean#L127-L133) | [compression L378](compression.tex#L378) |
| [`coarse_time_asymptotic`](../DFVS/Lift.lean#L136-L149) · [statement](../DFVS/Lift.lean#L136-L137) · [proof](../DFVS/Lift.lean#L138-L149) | §8 |

### [Reduction](../DFVS/Reduction.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Compression.arcCount`](../DFVS/Reduction.lean#L17-L18) | §8 |
| [`Compression.charge`](../DFVS/Reduction.lean#L22) | §8 |
| [`Compression.charge_dominates`](../DFVS/Reduction.lean#L24-L30) · [statement](../DFVS/Reduction.lean#L24-L26) · [proof](../DFVS/Reduction.lean#L27-L30) | [compression L124](compression.tex#L124) |
| [`Compression.weighted_sum_le`](../DFVS/Reduction.lean#L32-L39) · [statement](../DFVS/Reduction.lean#L32-L34) · [proof](../DFVS/Reduction.lean#L35-L39) | [compression L140](compression.tex#L140) |
| [`Compression.KnownOracle`](../DFVS/Reduction.lean#L41-L42) | §8 |
| [`Compression.oracle`](../DFVS/Reduction.lean#L48-L50) | §8 |
| [`Compression.KnownBound`](../DFVS/Reduction.lean#L54-L56) | §8 |
| [`Compression.oracle_bound`](../DFVS/Reduction.lean#L58-L63) · [statement](../DFVS/Reduction.lean#L58-L59) · [proof](../DFVS/Reduction.lean#L60-L63) | [compression L135](compression.tex#L135), [compression L140](compression.tex#L140), [conclusion L52](conclusion.tex#L52) |
| [`Compression.direct`](../DFVS/Reduction.lean#L67-L72) · [statement](../DFVS/Reduction.lean#L67-L70) · [proof](../DFVS/Reduction.lean#L71-L72) | [compression L276](compression.tex#L276) |
| [`Compression.ArcCorrect`](../DFVS/Reduction.lean#L74-L76) | §8 |
| [`Compression.projectRun`](../DFVS/Reduction.lean#L82-L83) | §8 |
| [`Compression.project_correct`](../DFVS/Reduction.lean#L86-L96) · [statement](../DFVS/Reduction.lean#L86-L88) · [proof](../DFVS/Reduction.lean#L89-L96) | §8 |

### [Measured](../DFVS/Measured.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Compression.trial`](../DFVS/Measured.lean#L20-L28) (private) | §8 |
| [`Compression.compress_eq`](../DFVS/Measured.lean#L30-L39) (private) · [statement](../DFVS/Measured.lean#L30-L32) · [proof](../DFVS/Measured.lean#L33-L39) | §8 |
| [`Compression.Tracks.mk`](../DFVS/Measured.lean#L41) (private) | §8 |
| [`Compression.Tracks`](../DFVS/Measured.lean#L41-L44) (private) | §8 |
| [`Compression.Tracks.casesOn`](../DFVS/Measured.lean#L41-L44) (private) | §8 |
| [`Compression.Tracks.rec`](../DFVS/Measured.lean#L41-L44) (private) | §8 |
| [`Compression.Tracks.recOn`](../DFVS/Measured.lean#L41-L44) (private) | §8 |
| [`Compression.Tracks.out`](../DFVS/Measured.lean#L42) (private) | §8 |
| [`Compression.Tracks.work`](../DFVS/Measured.lean#L43) (private) | §8 |
| [`Compression.Tracks.budget`](../DFVS/Measured.lean#L44) (private) | §8 |
| [`Compression.trial_tracks`](../DFVS/Measured.lean#L46-L61) (private) · [statement](../DFVS/Measured.lean#L46-L48) · [proof](../DFVS/Measured.lean#L49-L61) | §8 |
| [`Compression.trial_head`](../DFVS/Measured.lean#L63-L75) (private) · [statement](../DFVS/Measured.lean#L63-L65) · [proof](../DFVS/Measured.lean#L66-L75) | §8 |
| [`Compression.arcCount_remove_le`](../DFVS/Measured.lean#L79-L83) · [statement](../DFVS/Measured.lean#L79-L80) · [proof](../DFVS/Measured.lean#L81-L83) | §8 |
| [`Compression.measuredCall`](../DFVS/Measured.lean#L90-L94) | [algorithm L438](algorithm.tex#L438), [guide L113](guide.tex#L113), [ram L187](ram.tex#L187) |
| [`Compression.measuredCall_work`](../DFVS/Measured.lean#L96-L100) · [statement](../DFVS/Measured.lean#L96-L97) · [proof](../DFVS/Measured.lean#L98-L100) | [algorithm L455](algorithm.tex#L455) |
| [`Compression.measuredCall_out`](../DFVS/Measured.lean#L102-L109) · [statement](../DFVS/Measured.lean#L102-L103) · [proof](../DFVS/Measured.lean#L104-L109) | [algorithm L451](algorithm.tex#L451) |
| [`Compression.call_slack`](../DFVS/Measured.lean#L112-L116) (private) · [statement](../DFVS/Measured.lean#L112-L114) · [proof](../DFVS/Measured.lean#L115-L116) | [compression L202](compression.tex#L202) |
| [`Compression.measuredCall_le`](../DFVS/Measured.lean#L118-L120) · [statement](../DFVS/Measured.lean#L118-L119) · [proof](../DFVS/Measured.lean#L120) | §8 |
| [`Compression.measuredCall_budget`](../DFVS/Measured.lean#L122-L126) (private) · [statement](../DFVS/Measured.lean#L122-L123) · [proof](../DFVS/Measured.lean#L124-L126) | §8 |
| [`Compression.guesses_head`](../DFVS/Measured.lean#L134-L145) (private) · [statement](../DFVS/Measured.lean#L134) · [proof](../DFVS/Measured.lean#L135-L145) | §8 |
| [`Compression.measuredBranch`](../DFVS/Measured.lean#L149-L156) | §8 |
| [`Compression.reserve`](../DFVS/Measured.lean#L158) (private) | §8 |
| [`Compression.reserve_le`](../DFVS/Measured.lean#L160-L169) (private) · [statement](../DFVS/Measured.lean#L160-L161) · [proof](../DFVS/Measured.lean#L162-L169) | §8 |
| [`Compression.branch_tracks`](../DFVS/Measured.lean#L171-L205) (private) · [statement](../DFVS/Measured.lean#L171-L176) · [proof](../DFVS/Measured.lean#L177-L205) | §8 |
| [`Compression.measuredCompress`](../DFVS/Measured.lean#L207-L208) | §8 |
| [`Compression.compress_tracks`](../DFVS/Measured.lean#L210-L227) (private) · [statement](../DFVS/Measured.lean#L210-L214) · [proof](../DFVS/Measured.lean#L215-L227) | [compression L212](compression.tex#L212) |
| [`Compression.measuredRestore`](../DFVS/Measured.lean#L231-L236) | §8 |
| [`Compression.measuredInsert`](../DFVS/Measured.lean#L238-L246) | §8 |
| [`Compression.keep`](../DFVS/Measured.lean#L251-L253) (private) | §8 |
| [`Compression.debt`](../DFVS/Measured.lean#L255-L257) (private) | §8 |
| [`Compression.debt_le`](../DFVS/Measured.lean#L260-L261) (private) · [statement](../DFVS/Measured.lean#L260-L261) · [proof](../DFVS/Measured.lean#L261) | §8 |
| [`Compression.debt_step`](../DFVS/Measured.lean#L264-L268) (private) · [statement](../DFVS/Measured.lean#L264-L265) · [proof](../DFVS/Measured.lean#L266-L268) | §8 |
| [`Compression.keep_step`](../DFVS/Measured.lean#L271-L277) (private) · [statement](../DFVS/Measured.lean#L271-L272) · [proof](../DFVS/Measured.lean#L273-L277) | §8 |
| [`Compression.keep_le`](../DFVS/Measured.lean#L280-L284) (private) · [statement](../DFVS/Measured.lean#L280-L281) · [proof](../DFVS/Measured.lean#L282-L284) | §8 |
| [`Compression.plainRestore`](../DFVS/Measured.lean#L286-L288) (private) | §8 |
| [`Compression.restore_step`](../DFVS/Measured.lean#L290-L320) (private) · [statement](../DFVS/Measured.lean#L290-L298) · [proof](../DFVS/Measured.lean#L299-L320) | §8 |
| [`Compression.insert_tracks`](../DFVS/Measured.lean#L322-L342) (private) · [statement](../DFVS/Measured.lean#L322-L327) · [proof](../DFVS/Measured.lean#L328-L342) | [compression L252](compression.tex#L252) |
| [`Compression.measuredLeast`](../DFVS/Measured.lean#L347-L357) | §8 |
| [`Compression.carry`](../DFVS/Measured.lean#L359-L361) (private) | §8 |
| [`Compression.least_tracks`](../DFVS/Measured.lean#L363-L404) (private) · [statement](../DFVS/Measured.lean#L363-L367) · [proof](../DFVS/Measured.lean#L368-L404) | [compression L257](compression.tex#L257) |
| [`Compression.measuredOracle`](../DFVS/Measured.lean#L409-L413) | [compression L162](compression.tex#L162), [guide L107](guide.tex#L107) |
| [`Compression.measuredOracle_spec`](../DFVS/Measured.lean#L417-L430) · [statement](../DFVS/Measured.lean#L417-L420) · [proof](../DFVS/Measured.lean#L421-L430) | [compression L170](compression.tex#L170), [compression L178](compression.tex#L178) |
| [`Compression.measuredOracle_bound`](../DFVS/Measured.lean#L432-L440) · [statement](../DFVS/Measured.lean#L432-L433) · [proof](../DFVS/Measured.lean#L434-L440) | [compression L170](compression.tex#L170), [compression L178](compression.tex#L178) |

### [Arcs](../DFVS/Arcs.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Arcs.Node`](../DFVS/Arcs.lean#L18) | §8 |
| [`Arcs.remaining`](../DFVS/Arcs.lean#L20-L21) | §8 |
| [`Arcs.FAS`](../DFVS/Arcs.lean#L23) | §8 |
| [`Arcs.subdivide`](../DFVS/Arcs.lean#L25-L28) | §8 |
| [`Arcs.orig`](../DFVS/Arcs.lean#L30-L32) (private) | §8 |
| [`Arcs.project_walk`](../DFVS/Arcs.lean#L38-L77) (private) · [statement](../DFVS/Arcs.lean#L38-L41) · [proof](../DFVS/Arcs.lean#L42-L77) | §8 |
| [`Arcs.toFVS`](../DFVS/Arcs.lean#L79-L84) · [statement](../DFVS/Arcs.lean#L79-L80) · [proof](../DFVS/Arcs.lean#L81-L84) | §8 |
| [`Arcs.lift`](../DFVS/Arcs.lean#L88) | §8 |
| [`Arcs.lift_fvs`](../DFVS/Arcs.lean#L90-L92) · [statement](../DFVS/Arcs.lean#L90-L91) · [proof](../DFVS/Arcs.lean#L92) | [compression L348](compression.tex#L348) |
| [`Arcs.lift_card`](../DFVS/Arcs.lean#L94-L95) · [statement](../DFVS/Arcs.lean#L94-L95) · [proof](../DFVS/Arcs.lean#L95) | §8 |
| [`Arcs.survivor`](../DFVS/Arcs.lean#L98-L109) · [statement](../DFVS/Arcs.lean#L98-L99) · [proof](../DFVS/Arcs.lean#L100-L109) | [compression L352](compression.tex#L352) |
| [`Arcs.project`](../DFVS/Arcs.lean#L113-L114) | §8 |
| [`Arcs.mem_project`](../DFVS/Arcs.lean#L116-L117) · [statement](../DFVS/Arcs.lean#L116) · [proof](../DFVS/Arcs.lean#L117) | §8 |
| [`Arcs.project_card`](../DFVS/Arcs.lean#L119-L124) · [statement](../DFVS/Arcs.lean#L119) · [proof](../DFVS/Arcs.lean#L120-L124) | §8 |
| [`Arcs.lift_walk`](../DFVS/Arcs.lean#L126-L138) (private) · [statement](../DFVS/Arcs.lean#L126-L128) · [proof](../DFVS/Arcs.lean#L129-L138) | §8 |
| [`Arcs.toFAS`](../DFVS/Arcs.lean#L140-L143) · [statement](../DFVS/Arcs.lean#L140-L141) · [proof](../DFVS/Arcs.lean#L142-L143) | [compression L358](compression.tex#L358) |
| [`Arcs.reduction`](../DFVS/Arcs.lean#L146-L153) · [statement](../DFVS/Arcs.lean#L146-L148) · [proof](../DFVS/Arcs.lean#L149-L153) | [compression L325](compression.tex#L325), [compression L338](compression.tex#L338), [guide L38](guide.tex#L38) |
| [`Arcs.vertex_count`](../DFVS/Arcs.lean#L158-L160) · [statement](../DFVS/Arcs.lean#L158-L159) · [proof](../DFVS/Arcs.lean#L160) | [compression L372](compression.tex#L372) |
| [`Arcs.arc_count`](../DFVS/Arcs.lean#L166-L188) · [statement](../DFVS/Arcs.lean#L166-L168) · [proof](../DFVS/Arcs.lean#L169-L188) | [compression L372](compression.tex#L372) |

## [9. A decomposition for recursive compression](recursive.tex)

### [Recursive](../DFVS/Recursive.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.Graph.mk`](../DFVS/Recursive.lean#L23) | §9 |
| [`Recursive.Graph.mk.noConfusion`](../DFVS/Recursive.lean#L23) | §9 |
| [`Recursive.Graph`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.casesOn`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.noConfusion`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.rec`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.recOn`](../DFVS/Recursive.lean#L23-L26) | §9 |
| [`Recursive.Graph.V`](../DFVS/Recursive.lean#L24) | §9 |
| [`Recursive.Graph.fin`](../DFVS/Recursive.lean#L25) | §9 |
| [`Recursive.Graph.G`](../DFVS/Recursive.lean#L26) | §9 |
| [`Recursive.Graph.size`](../DFVS/Recursive.lean#L31) | §9 |
| [`Recursive.Graph.induce`](../DFVS/Recursive.lean#L33-L34) | §9 |
| [`Recursive.Graph.Yes`](../DFVS/Recursive.lean#L36) | §9 |
| [`Recursive.project`](../DFVS/Recursive.lean#L40-L41) | §9 |
| [`Recursive.promote`](../DFVS/Recursive.lean#L43-L44) | §9 |
| [`Recursive.project_sub`](../DFVS/Recursive.lean#L46-L49) · [statement](../DFVS/Recursive.lean#L46) · [proof](../DFVS/Recursive.lean#L47-L49) | §9 |
| [`Recursive.promote_sub`](../DFVS/Recursive.lean#L51-L54) · [statement](../DFVS/Recursive.lean#L51) · [proof](../DFVS/Recursive.lean#L52-L54) | §9 |
| [`Recursive.promote_card`](../DFVS/Recursive.lean#L56-L57) · [statement](../DFVS/Recursive.lean#L56) · [proof](../DFVS/Recursive.lean#L57) | §9 |
| [`Recursive.project_card`](../DFVS/Recursive.lean#L59-L60) · [statement](../DFVS/Recursive.lean#L59) · [proof](../DFVS/Recursive.lean#L60) | §9 |
| [`Recursive.project_solution`](../DFVS/Recursive.lean#L62-L69) · [statement](../DFVS/Recursive.lean#L62-L63) · [proof](../DFVS/Recursive.lean#L64-L69) | [recursive L32](recursive.tex#L32) |
| [`Recursive.promoted_solution`](../DFVS/Recursive.lean#L71-L73) · [statement](../DFVS/Recursive.lean#L71-L72) · [proof](../DFVS/Recursive.lean#L73) | §9 |
| [`Recursive.Blocks`](../DFVS/Recursive.lean#L76-L78) | [recursive L22](recursive.tex#L22) |
| [`Recursive.local_walk`](../DFVS/Recursive.lean#L80-L92) (private) · [statement](../DFVS/Recursive.lean#L80-L82) · [proof](../DFVS/Recursive.lean#L83-L92) | §9 |
| [`Recursive.combine`](../DFVS/Recursive.lean#L94-L107) · [statement](../DFVS/Recursive.lean#L94-L96) · [proof](../DFVS/Recursive.lean#L97-L107) | [recursive L29](recursive.tex#L29) |
| [`Recursive.restrict_remove`](../DFVS/Recursive.lean#L109-L114) (private) · [statement](../DFVS/Recursive.lean#L109-L110) · [proof](../DFVS/Recursive.lean#L111-L114) | §9 |
| [`Recursive.strict_budget`](../DFVS/Recursive.lean#L116-L125) (private) · [statement](../DFVS/Recursive.lean#L116-L117) · [proof](../DFVS/Recursive.lean#L118-L125) | §9 |
| [`Recursive.localArcs`](../DFVS/Recursive.lean#L127-L128) (private) | §9 |
| [`Recursive.subarcs`](../DFVS/Recursive.lean#L130-L136) (private) · [statement](../DFVS/Recursive.lean#L130-L131) · [proof](../DFVS/Recursive.lean#L132-L136) | §9 |
| [`Recursive.child_size`](../DFVS/Recursive.lean#L138-L154) · [statement](../DFVS/Recursive.lean#L138-L139) · [proof](../DFVS/Recursive.lean#L140-L154) | [recursive L20](recursive.tex#L20) |
| [`Recursive.Plan.mk`](../DFVS/Recursive.lean#L156) | §9 |
| [`Recursive.Plan.mk.noConfusion`](../DFVS/Recursive.lean#L156) | §9 |
| [`Recursive.Plan`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.casesOn`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.noConfusion`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.rec`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.recOn`](../DFVS/Recursive.lean#L156-L160) | §9 |
| [`Recursive.Plan.S`](../DFVS/Recursive.lean#L157) | §9 |
| [`Recursive.Plan.A`](../DFVS/Recursive.lean#L158) | §9 |
| [`Recursive.Plan.B`](../DFVS/Recursive.lean#L159) | §9 |
| [`Recursive.Plan.budget`](../DFVS/Recursive.lean#L160) | §9 |
| [`Recursive.Plan.left`](../DFVS/Recursive.lean#L162) | §9 |
| [`Recursive.Plan.right`](../DFVS/Recursive.lean#L163) | §9 |
| [`Recursive.Good`](../DFVS/Recursive.lean#L169-L174) | [recursive L35](recursive.tex#L35) |
| [`Recursive.children_yes`](../DFVS/Recursive.lean#L176-L190) · [statement](../DFVS/Recursive.lean#L176-L177) · [proof](../DFVS/Recursive.lean#L178-L190) | [recursive L48](recursive.tex#L48), [recursive L53](recursive.tex#L53) |
| [`Recursive.Split`](../DFVS/Recursive.lean#L194) | §9 |
| [`Recursive.Structural`](../DFVS/Recursive.lean#L196-L198) | §9 |
| [`Recursive.unit`](../DFVS/Recursive.lean#L200) | [conclusion L8](conclusion.tex#L8) |
| [`Recursive.fee`](../DFVS/Recursive.lean#L201) | [conclusion L8](conclusion.tex#L8) |
| [`Recursive.fee_le`](../DFVS/Recursive.lean#L203-L210) (private) · [statement](../DFVS/Recursive.lean#L203) · [proof](../DFVS/Recursive.lean#L204-L210) | §9 |
| [`Recursive.child_cost`](../DFVS/Recursive.lean#L214-L226) · [statement](../DFVS/Recursive.lean#L214-L216) · [proof](../DFVS/Recursive.lean#L217-L226) | [conclusion L18](conclusion.tex#L18), [conclusion L26](conclusion.tex#L26) |
| [`Recursive.merge`](../DFVS/Recursive.lean#L228-L233) | [conclusion L37](conclusion.tex#L37) |
| [`Recursive.impossible`](../DFVS/Recursive.lean#L235-L238) (private) · [statement](../DFVS/Recursive.lean#L235-L236) · [proof](../DFVS/Recursive.lean#L237-L238) | §9 |
| [`Recursive.merge_spec`](../DFVS/Recursive.lean#L240-L286) · [statement](../DFVS/Recursive.lean#L240-L244) · [proof](../DFVS/Recursive.lean#L245-L286) | [conclusion L35](conclusion.tex#L35), [conclusion L41](conclusion.tex#L41) |
| [`Recursive.search`](../DFVS/Recursive.lean#L288-L299) | §9 |
| [`Recursive.search_spec`](../DFVS/Recursive.lean#L301-L341) · [statement](../DFVS/Recursive.lean#L301-L304) · [proof](../DFVS/Recursive.lean#L305-L341) | [conclusion L58](conclusion.tex#L58), [conclusion L67](conclusion.tex#L67) |
| [`Recursive.solve`](../DFVS/Recursive.lean#L343-L344) | [conclusion L84](conclusion.tex#L84) |
| [`Recursive.solve_spec`](../DFVS/Recursive.lean#L346-L363) · [statement](../DFVS/Recursive.lean#L346-L349) · [proof](../DFVS/Recursive.lean#L350-L363) | [conclusion L58](conclusion.tex#L58), [conclusion L67](conclusion.tex#L67) |
| [`Recursive.dfvs`](../DFVS/Recursive.lean#L365-L369) · [statement](../DFVS/Recursive.lean#L365-L368) · [proof](../DFVS/Recursive.lean#L369) | §9 |
| [`Recursive.dfas`](../DFVS/Recursive.lean#L371-L379) · [statement](../DFVS/Recursive.lean#L371-L376) · [proof](../DFVS/Recursive.lean#L377-L379) | §9 |

### [Blocks](../DFVS/Blocks.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.induce_mono`](../DFVS/Blocks.lean#L22-L34) · [statement](../DFVS/Blocks.lean#L22) · [proof](../DFVS/Blocks.lean#L23-L34) | §9 |
| [`Recursive.induce_empty`](../DFVS/Blocks.lean#L36-L43) · [statement](../DFVS/Blocks.lean#L36) · [proof](../DFVS/Blocks.lean#L37-L43) | §9 |
| [`Recursive.induce_univ`](../DFVS/Blocks.lean#L45-L58) · [statement](../DFVS/Blocks.lean#L45) · [proof](../DFVS/Blocks.lean#L46-L58) | §9 |
| [`Recursive.confined`](../DFVS/Blocks.lean#L61-L69) · [statement](../DFVS/Blocks.lean#L61-L62) · [proof](../DFVS/Blocks.lean#L63-L69) | §9 |
| [`Recursive.cyclic_induce`](../DFVS/Blocks.lean#L73-L86) · [statement](../DFVS/Blocks.lean#L73-L75) · [proof](../DFVS/Blocks.lean#L76-L86) | §9 |
| [`Recursive.Blocks.skip`](../DFVS/Blocks.lean#L88-L98) · [statement](../DFVS/Blocks.lean#L88-L89) · [proof](../DFVS/Blocks.lean#L90-L98) | §9 |
| [`Recursive.case_outer`](../DFVS/Blocks.lean#L100-L110) (private) · [statement](../DFVS/Blocks.lean#L100-L103) · [proof](../DFVS/Blocks.lean#L104-L110) | §9 |
| [`Recursive.Blocks.swap`](../DFVS/Blocks.lean#L112-L113) · [statement](../DFVS/Blocks.lean#L112) · [proof](../DFVS/Blocks.lean#L113) | §9 |
| [`Recursive.Blocks.cut`](../DFVS/Blocks.lean#L116-L137) · [statement](../DFVS/Blocks.lean#L116-L117) · [proof](../DFVS/Blocks.lean#L118-L137) | [recursive L231](recursive.tex#L231) |
| [`Recursive.Blocks.inter`](../DFVS/Blocks.lean#L139-L145) · [statement](../DFVS/Blocks.lean#L139-L140) · [proof](../DFVS/Blocks.lean#L141-L145) | §9 |
| [`Recursive.regionPlan`](../DFVS/Blocks.lean#L149-L159) | [indexedsplit L254](indexedsplit.tex#L254) |
| [`Recursive.regionPlan_spec`](../DFVS/Blocks.lean#L161-L195) · [statement](../DFVS/Blocks.lean#L161-L168) · [proof](../DFVS/Blocks.lean#L169-L195) | [recursive L245](recursive.tex#L245) |
| [`Recursive.region_cases`](../DFVS/Blocks.lean#L197-L206) · [statement](../DFVS/Blocks.lean#L197-L202) · [proof](../DFVS/Blocks.lean#L203-L206) | §9 |

### [RootCut](../DFVS/RootCut.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.Allowed`](../DFVS/RootCut.lean#L14-L15) | [recursive L68](recursive.tex#L68) |
| [`Recursive.allowed_iff`](../DFVS/RootCut.lean#L17-L32) · [statement](../DFVS/RootCut.lean#L17-L18) · [proof](../DFVS/RootCut.lean#L19-L32) | [recursive L70](recursive.tex#L70) |
| [`Recursive.root_cut_pos`](../DFVS/RootCut.lean#L34-L44) · [statement](../DFVS/RootCut.lean#L34-L35) · [proof](../DFVS/RootCut.lean#L36-L44) | [recursive L75](recursive.tex#L75) |
| [`Recursive.solution_cut`](../DFVS/RootCut.lean#L46-L57) · [statement](../DFVS/RootCut.lean#L46-L47) · [proof](../DFVS/RootCut.lean#L48-L57) | [recursive L85](recursive.tex#L85) |
| [`Recursive.shrink`](../DFVS/RootCut.lean#L59-L60) | §9 |
| [`Recursive.shrink_good`](../DFVS/RootCut.lean#L62-L78) · [statement](../DFVS/RootCut.lean#L62-L65) · [proof](../DFVS/RootCut.lean#L66-L78) | [recursive L79](recursive.tex#L79), [recursive L85](recursive.tex#L85) |
| [`Recursive.rootQuery`](../DFVS/RootCut.lean#L80-L81) | §9 |
| [`Recursive.rootQuery_spec`](../DFVS/RootCut.lean#L83-L92) · [statement](../DFVS/RootCut.lean#L83-L86) · [proof](../DFVS/RootCut.lean#L87-L92) | [recursive L225](recursive.tex#L225) |

### [Median](../DFVS/Median.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Median.Optimal`](../DFVS/Median.lean#L18-L19) | [recursive L95](recursive.tex#L95) |
| [`Median.Junction.mk`](../DFVS/Median.lean#L22) | §9 |
| [`Median.Junction`](../DFVS/Median.lean#L22-L27) | [recursive L95](recursive.tex#L95) |
| [`Median.Junction.casesOn`](../DFVS/Median.lean#L22-L27) | §9 |
| [`Median.Junction.rec`](../DFVS/Median.lean#L22-L27) | §9 |
| [`Median.Junction.recOn`](../DFVS/Median.lean#L22-L27) | §9 |
| [`Median.Junction.sub`](../DFVS/Median.lean#L24) | §9 |
| [`Median.Junction.light`](../DFVS/Median.lean#L25) | §9 |
| [`Median.Junction.heavy`](../DFVS/Median.lean#L26) | §9 |
| [`Median.Junction.adjacent`](../DFVS/Median.lean#L27) | §9 |
| [`Median.uncross`](../DFVS/Median.lean#L29-L50) · [statement](../DFVS/Median.lean#L29-L32) · [proof](../DFVS/Median.lean#L33-L50) | [recursive L122](recursive.tex#L122) |
| [`Median.raise_lower`](../DFVS/Median.lean#L55-L68) (private) · [statement](../DFVS/Median.lean#L55-L59) · [proof](../DFVS/Median.lean#L60-L68) | §9 |
| [`Median.lower_upper`](../DFVS/Median.lean#L73-L100) (private) · [statement](../DFVS/Median.lean#L73-L77) · [proof](../DFVS/Median.lean#L78-L100) | §9 |
| [`Median.Junction.bounds`](../DFVS/Median.lean#L105-L135) · [statement](../DFVS/Median.lean#L105-L108) · [proof](../DFVS/Median.lean#L109-L135) | [recursive L113](recursive.tex#L113), [recursive L118](recursive.tex#L118) |
| [`Median.least_card`](../DFVS/Median.lean#L138-L145) (private) · [statement](../DFVS/Median.lean#L138-L139) · [proof](../DFVS/Median.lean#L140-L145) | §9 |
| [`Median.greatest_card`](../DFVS/Median.lean#L148-L155) (private) · [statement](../DFVS/Median.lean#L148-L149) · [proof](../DFVS/Median.lean#L150-L155) | §9 |
| [`Median.junction_exists`](../DFVS/Median.lean#L158-L176) · [statement](../DFVS/Median.lean#L158-L160) · [proof](../DFVS/Median.lean#L161-L176) | [recursive L109](recursive.tex#L109) |
| [`Median.median`](../DFVS/Median.lean#L178-L188) · [statement](../DFVS/Median.lean#L178-L186) · [proof](../DFVS/Median.lean#L187-L188) | §9 |

### [DFVS.Pivot](../DFVS/Pivot.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.mass`](../DFVS/Pivot.lean#L18) | §9 |
| [`Recursive.Selector`](../DFVS/Pivot.lean#L20) | §9 |
| [`Recursive.Balanced`](../DFVS/Pivot.lean#L22-L27) | §9 |
| [`Recursive.gap`](../DFVS/Pivot.lean#L29-L30) | §9 |
| [`Recursive.extend`](../DFVS/Pivot.lean#L32-L33) | §9 |
| [`Recursive.Stage.mk`](../DFVS/Pivot.lean#L35) | §9 |
| [`Recursive.Stage`](../DFVS/Pivot.lean#L35-L39) | [recursive L252](recursive.tex#L252) |
| [`Recursive.Stage.casesOn`](../DFVS/Pivot.lean#L35-L39) | §9 |
| [`Recursive.Stage.rec`](../DFVS/Pivot.lean#L35-L39) | §9 |
| [`Recursive.Stage.recOn`](../DFVS/Pivot.lean#L35-L39) | §9 |
| [`Recursive.Stage.root`](../DFVS/Pivot.lean#L36) | §9 |
| [`Recursive.Stage.blocks`](../DFVS/Pivot.lean#L37) | §9 |
| [`Recursive.Stage.size`](../DFVS/Pivot.lean#L38) | §9 |
| [`Recursive.Stage.progress`](../DFVS/Pivot.lean#L39) | §9 |
| [`Recursive.start_stage`](../DFVS/Pivot.lean#L41-L47) · [statement](../DFVS/Pivot.lean#L41-L42) · [proof](../DFVS/Pivot.lean#L43-L47) | [recursive L259](recursive.tex#L259) |
| [`Recursive.next_stage`](../DFVS/Pivot.lean#L49-L73) · [statement](../DFVS/Pivot.lean#L49-L56) · [proof](../DFVS/Pivot.lean#L57-L73) | [recursive L262](recursive.tex#L262) |

### [Decompose](../DFVS/Decompose.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.finiteSelector`](../DFVS/Decompose.lean#L18-L22) | §9 |
| [`Recursive.finite_balanced`](../DFVS/Decompose.lean#L24-L27) · [statement](../DFVS/Decompose.lean#L24) · [proof](../DFVS/Decompose.lean#L25-L27) | §9 |
| [`Recursive.descend`](../DFVS/Decompose.lean#L30-L44) | §9 |
| [`Recursive.descend_spec`](../DFVS/Decompose.lean#L46-L93) · [statement](../DFVS/Decompose.lean#L46-L48) · [proof](../DFVS/Decompose.lean#L49-L93) | [recursive L221](recursive.tex#L221) |
| [`Recursive.splitWith`](../DFVS/Decompose.lean#L97-L101) | §9 |
| [`Recursive.split_structural`](../DFVS/Decompose.lean#L103-L127) · [statement](../DFVS/Decompose.lean#L103-L104) · [proof](../DFVS/Decompose.lean#L105-L127) | [guide L22](guide.tex#L22), [recursive L214](recursive.tex#L214), [recursive L221](recursive.tex#L221) |
| [`Recursive.split_rounds`](../DFVS/Decompose.lean#L131-L135) · [statement](../DFVS/Decompose.lean#L131-L133) · [proof](../DFVS/Decompose.lean#L134-L135) | §9 |

### [Chain](../DFVS/Chain.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flow.Network.Numbering.mk`](../DFVS/Chain.lean#L24) | §9 |
| [`Flow.Network.Numbering.mk.noConfusion`](../DFVS/Chain.lean#L24) | §9 |
| [`Flow.Network.Numbering`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.casesOn`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.noConfusion`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.rec`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.recOn`](../DFVS/Chain.lean#L24-L28) | §9 |
| [`Flow.Network.Numbering.rank`](../DFVS/Chain.lean#L25) | §9 |
| [`Flow.Network.Numbering.small`](../DFVS/Chain.lean#L26) | §9 |
| [`Flow.Network.Numbering.anti`](../DFVS/Chain.lean#L27) | §9 |
| [`Flow.Network.Numbering.tied`](../DFVS/Chain.lean#L28) | §9 |
| [`Flow.Network.numbering`](../DFVS/Chain.lean#L33-L37) | §9 |
| [`Flow.Network.numbering_visits`](../DFVS/Chain.lean#L40-L54) · [statement](../DFVS/Chain.lean#L40-L41) · [proof](../DFVS/Chain.lean#L42-L54) | [recursive L306](recursive.tex#L306) |
| [`Flow.Network.Numbering.side`](../DFVS/Chain.lean#L56-L57) | §9 |
| [`Flow.Network.Numbering.mem_side`](../DFVS/Chain.lean#L59-L61) · [statement](../DFVS/Chain.lean#L59-L60) · [proof](../DFVS/Chain.lean#L61) | §9 |
| [`Flow.Network.Numbering.side_src`](../DFVS/Chain.lean#L63-L65) · [statement](../DFVS/Chain.lean#L63-L64) · [proof](../DFVS/Chain.lean#L65) | §9 |
| [`Flow.Network.Numbering.side_closed`](../DFVS/Chain.lean#L67-L71) · [statement](../DFVS/Chain.lean#L67-L68) · [proof](../DFVS/Chain.lean#L69-L71) | §9 |
| [`Flow.Network.Numbering.side_mono`](../DFVS/Chain.lean#L73-L76) · [statement](../DFVS/Chain.lean#L73-L74) · [proof](../DFVS/Chain.lean#L75-L76) | §9 |
| [`Flow.Network.Numbering.side_jump`](../DFVS/Chain.lean#L78-L83) · [statement](../DFVS/Chain.lean#L78-L79) · [proof](../DFVS/Chain.lean#L80-L83) | §9 |
| [`Flow.Network.minimum_closed`](../DFVS/Chain.lean#L87-L96) · [statement](../DFVS/Chain.lean#L87-L88) · [proof](../DFVS/Chain.lean#L89-L96) | [recursive L154](recursive.tex#L154) |
| [`Flow.Network.Numbering.minimum`](../DFVS/Chain.lean#L98-L114) · [statement](../DFVS/Chain.lean#L98-L99) · [proof](../DFVS/Chain.lean#L100-L114) | §9 |
| [`Flow.Network.Numbering.extremes`](../DFVS/Chain.lean#L116-L123) · [statement](../DFVS/Chain.lean#L116-L118) · [proof](../DFVS/Chain.lean#L119-L123) | §9 |
| [`Flow.Network.lastFlow`](../DFVS/Chain.lean#L128-L130) | §9 |
| [`Flow.Network.capped_last`](../DFVS/Chain.lean#L135-L154) · [statement](../DFVS/Chain.lean#L135-L137) · [proof](../DFVS/Chain.lean#L138-L154) | [recursive L297](recursive.tex#L297) |
| [`Flow.Network.lastFlow_eq`](../DFVS/Chain.lean#L156-L166) · [statement](../DFVS/Chain.lean#L156-L158) · [proof](../DFVS/Chain.lean#L159-L166) | §9 |
| [`Flow.Network.lastFlow_spec`](../DFVS/Chain.lean#L169-L186) · [statement](../DFVS/Chain.lean#L169-L171) · [proof](../DFVS/Chain.lean#L172-L186) | [recursive L152](recursive.tex#L152) |

### [Select](../DFVS/Select.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.rootNet`](../DFVS/Select.lean#L18-L19) | §9 |
| [`Recursive.finalFlow`](../DFVS/Select.lean#L21-L22) | §9 |
| [`Recursive.Order`](../DFVS/Select.lean#L24-L25) | §9 |
| [`Recursive.Order.layer`](../DFVS/Select.lean#L27) | §9 |
| [`Recursive.encoded`](../DFVS/Select.lean#L29-L33) · [statement](../DFVS/Select.lean#L29-L30) · [proof](../DFVS/Select.lean#L31-L33) | §9 |
| [`Recursive.decoded`](../DFVS/Select.lean#L35-L40) · [statement](../DFVS/Select.lean#L35-L37) · [proof](../DFVS/Select.lean#L38-L40) | §9 |
| [`Recursive.Order.Optimality.mk`](../DFVS/Select.lean#L42) | §9 |
| [`Recursive.Order.Optimality`](../DFVS/Select.lean#L42-L47) | §9 |
| [`Recursive.Order.Optimality.casesOn`](../DFVS/Select.lean#L42-L47) | §9 |
| [`Recursive.Order.Optimality.rec`](../DFVS/Select.lean#L42-L47) | §9 |
| [`Recursive.Order.Optimality.recOn`](../DFVS/Select.lean#L42-L47) | §9 |
| [`Recursive.Order.Optimality.opt`](../DFVS/Select.lean#L43) | §9 |
| [`Recursive.Order.Optimality.extreme`](../DFVS/Select.lean#L44) | §9 |
| [`Recursive.Order.Optimality.adj`](../DFVS/Select.lean#L46) | §9 |
| [`Recursive.Order.ordered`](../DFVS/Select.lean#L49-L51) · [statement](../DFVS/Select.lean#L49-L50) · [proof](../DFVS/Select.lean#L51) | §9 |
| [`Recursive.Order.optimality`](../DFVS/Select.lean#L53-L86) · [statement](../DFVS/Select.lean#L53-L55) · [proof](../DFVS/Select.lean#L56-L86) | [recursive L148](recursive.tex#L148) |
| [`Recursive.Order.entry`](../DFVS/Select.lean#L88-L92) | §9 |
| [`Recursive.Order.entry_spec`](../DFVS/Select.lean#L94-L105) · [statement](../DFVS/Select.lean#L94-L95) · [proof](../DFVS/Select.lean#L96-L105) | [recursive L191](recursive.tex#L191) |
| [`Recursive.Order.events`](../DFVS/Select.lean#L109-L111) | §9 |
| [`Recursive.Order.events_length`](../DFVS/Select.lean#L113-L115) · [statement](../DFVS/Select.lean#L113) · [proof](../DFVS/Select.lean#L114-L115) | §9 |
| [`Recursive.count_filter`](../DFVS/Select.lean#L117-L124) (private) · [statement](../DFVS/Select.lean#L117-L118) · [proof](../DFVS/Select.lean#L119-L124) | §9 |
| [`Recursive.Order.events_count`](../DFVS/Select.lean#L126-L147) · [statement](../DFVS/Select.lean#L126-L127) · [proof](../DFVS/Select.lean#L128-L147) | [recursive L198](recursive.tex#L198) |
| [`Recursive.histogram`](../DFVS/Select.lean#L150-L152) | §9 |
| [`Recursive.histogram_spec`](../DFVS/Select.lean#L154-L160) · [statement](../DFVS/Select.lean#L154-L155) · [proof](../DFVS/Select.lean#L156-L160) | §9 |
| [`Recursive.cumulative`](../DFVS/Select.lean#L162-L163) | §9 |
| [`Recursive.cumulative_spec`](../DFVS/Select.lean#L165-L178) · [statement](../DFVS/Select.lean#L165-L166) · [proof](../DFVS/Select.lean#L167-L178) | §9 |
| [`Recursive.scan`](../DFVS/Select.lean#L181-L186) | §9 |
| [`Recursive.scan_spec`](../DFVS/Select.lean#L188-L206) · [statement](../DFVS/Select.lean#L188-L192) · [proof](../DFVS/Select.lean#L193-L206) | [medianscan L51](medianscan.tex#L51), [recursive L202](recursive.tex#L202) |
| [`Recursive.Order.fromTables`](../DFVS/Select.lean#L209-L214) | §9 |
| [`Recursive.Order.fromTables_eq`](../DFVS/Select.lean#L216-L219) · [statement](../DFVS/Select.lean#L216) · [proof](../DFVS/Select.lean#L217-L219) | §9 |
| [`Recursive.Order.pick`](../DFVS/Select.lean#L221-L227) | §9 |
| [`Recursive.Order.pick_spec`](../DFVS/Select.lean#L229-L253) · [statement](../DFVS/Select.lean#L229-L230) · [proof](../DFVS/Select.lean#L231-L253) | [recursive L205](recursive.tex#L205) |
| [`Recursive.Labeler`](../DFVS/Select.lean#L256) | §9 |
| [`Recursive.selectWith`](../DFVS/Select.lean#L258-L259) | §9 |
| [`Recursive.balancedWith`](../DFVS/Select.lean#L261-L264) · [statement](../DFVS/Select.lean#L261) · [proof](../DFVS/Select.lean#L262-L264) | §9 |
| [`Recursive.residualSelect`](../DFVS/Select.lean#L266-L267) | [recursive L144](recursive.tex#L144) |
| [`Recursive.residualBalanced`](../DFVS/Select.lean#L269) · [statement](../DFVS/Select.lean#L269) · [proof](../DFVS/Select.lean#L269) | [recursive L143](recursive.tex#L143), [recursive L148](recursive.tex#L148) |

### [SelectionCost](../DFVS/SelectionCost.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.rootQuery_final`](../DFVS/SelectionCost.lean#L23-L32) · [statement](../DFVS/SelectionCost.lean#L23-L27) · [proof](../DFVS/SelectionCost.lean#L28-L32) | [recursive L277](recursive.tex#L277) |
| [`Recursive.srcTable`](../DFVS/SelectionCost.lean#L35-L37) | §9 |
| [`Recursive.entry_lookup`](../DFVS/SelectionCost.lean#L39-L45) · [statement](../DFVS/SelectionCost.lean#L39-L43) · [proof](../DFVS/SelectionCost.lean#L44-L45) | §9 |
| [`Recursive.pickTables`](../DFVS/SelectionCost.lean#L49-L62) | [recursive L176](recursive.tex#L176) |
| [`Recursive.selectFlow`](../DFVS/SelectionCost.lean#L65-L70) | [recursive L176](recursive.tex#L176) |
| [`Recursive.selectFlow_eq`](../DFVS/SelectionCost.lean#L72-L78) · [statement](../DFVS/SelectionCost.lean#L72-L74) · [proof](../DFVS/SelectionCost.lean#L75-L78) | [recursive L209](recursive.tex#L209) |
| [`Recursive.selectionVisits`](../DFVS/SelectionCost.lean#L83-L87) | §9 |
| [`Recursive.selectionVisits_le`](../DFVS/SelectionCost.lean#L89-L107) · [statement](../DFVS/SelectionCost.lean#L89-L90) · [proof](../DFVS/SelectionCost.lean#L91-L107) | [recursive L318](recursive.tex#L318) |

### [SplitCost](../DFVS/SplitCost.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.residualOrder`](../DFVS/SplitCost.lean#L22-L23) | §9 |
| [`Recursive.residualOrder_eq`](../DFVS/SplitCost.lean#L25-L26) · [statement](../DFVS/SplitCost.lean#L25-L26) · [proof](../DFVS/SplitCost.lean#L26) | §9 |
| [`Recursive.regionVisits`](../DFVS/SplitCost.lean#L31-L38) | §9 |
| [`Recursive.regionVisits_le`](../DFVS/SplitCost.lean#L40-L53) · [statement](../DFVS/SplitCost.lean#L40-L41) · [proof](../DFVS/SplitCost.lean#L42-L53) | [recursive L341](recursive.tex#L341) |
| [`Recursive.failedVisits`](../DFVS/SplitCost.lean#L57-L59) | §9 |
| [`Recursive.stageVisits`](../DFVS/SplitCost.lean#L61-L62) | §9 |
| [`Recursive.failedVisits_le`](../DFVS/SplitCost.lean#L64-L71) · [statement](../DFVS/SplitCost.lean#L64-L65) · [proof](../DFVS/SplitCost.lean#L66-L71) | §9 |
| [`Recursive.stageVisits_le`](../DFVS/SplitCost.lean#L73-L80) · [statement](../DFVS/SplitCost.lean#L73-L74) · [proof](../DFVS/SplitCost.lean#L75-L80) | [recursive L349](recursive.tex#L349) |
| [`Recursive.networkSize_le`](../DFVS/SplitCost.lean#L82-L87) · [statement](../DFVS/SplitCost.lean#L82-L83) · [proof](../DFVS/SplitCost.lean#L84-L87) | §9 |
| [`Recursive.indexedSize_le`](../DFVS/SplitCost.lean#L89-L94) · [statement](../DFVS/SplitCost.lean#L89-L90) · [proof](../DFVS/SplitCost.lean#L91-L94) | [recursive L289](recursive.tex#L289) |
| [`Recursive.retainedRoot`](../DFVS/SplitCost.lean#L96-L99) | §9 |
| [`Recursive.retainedRoot_eq`](../DFVS/SplitCost.lean#L101-L102) · [statement](../DFVS/SplitCost.lean#L101) · [proof](../DFVS/SplitCost.lean#L102) | §9 |
| [`Recursive.rootStage`](../DFVS/SplitCost.lean#L106-L117) | [recursive L292](recursive.tex#L292) |
| [`Recursive.rootStage_eq`](../DFVS/SplitCost.lean#L119-L131) · [statement](../DFVS/SplitCost.lean#L119-L125) · [proof](../DFVS/SplitCost.lean#L126-L131) | [recursive L319](recursive.tex#L319) |
| [`Recursive.measuredRegions`](../DFVS/SplitCost.lean#L134-L148) | [recursive L324](recursive.tex#L324) |
| [`Recursive.measuredRegions_eq`](../DFVS/SplitCost.lean#L150-L155) · [statement](../DFVS/SplitCost.lean#L150-L151) · [proof](../DFVS/SplitCost.lean#L152-L155) | [recursive L339](recursive.tex#L339) |
| [`Recursive.meteredDescend`](../DFVS/SplitCost.lean#L157-L171) | §9 |
| [`Recursive.meteredDescend_spec`](../DFVS/SplitCost.lean#L173-L196) · [statement](../DFVS/SplitCost.lean#L173-L176) · [proof](../DFVS/SplitCost.lean#L177-L196) | [recursive L352](recursive.tex#L352) |
| [`Recursive.meteredSplit`](../DFVS/SplitCost.lean#L199-L205) | [guide L105](guide.tex#L105) |
| [`Recursive.splitCost`](../DFVS/SplitCost.lean#L207) | §9 |
| [`Recursive.meteredSplit_out`](../DFVS/SplitCost.lean#L209-L218) · [statement](../DFVS/SplitCost.lean#L209-L210) · [proof](../DFVS/SplitCost.lean#L211-L218) | [recursive L269](recursive.tex#L269), [recursive L274](recursive.tex#L274) |
| [`Recursive.splitCost_le`](../DFVS/SplitCost.lean#L220-L244) · [statement](../DFVS/SplitCost.lean#L220) · [proof](../DFVS/SplitCost.lean#L221-L244) | [recursive L269](recursive.tex#L269), [recursive L274](recursive.tex#L274) |
| [`Recursive.meteredSplit_spec`](../DFVS/SplitCost.lean#L246-L248) · [statement](../DFVS/SplitCost.lean#L246-L247) · [proof](../DFVS/SplitCost.lean#L248) | §9 |

## [10. Solving the recurrence](conclusion.tex)

### [Full](../DFVS/Full.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Recursive.Tracks`](../DFVS/Full.lean#L15) | [conclusion L88](conclusion.tex#L88) |
| [`Recursive.recombine`](../DFVS/Full.lean#L17-L21) | [guide L107](guide.tex#L107) |
| [`Recursive.recombine_tracks`](../DFVS/Full.lean#L23-L35) · [statement](../DFVS/Full.lean#L23-L26) · [proof](../DFVS/Full.lean#L27-L35) | [conclusion L101](conclusion.tex#L101), [conclusion L113](conclusion.tex#L113) |
| [`Recursive.measuredSearch`](../DFVS/Full.lean#L37-L49) | [conclusion L97](conclusion.tex#L97), [guide L104](guide.tex#L104) |
| [`Recursive.measuredSearch_tracks`](../DFVS/Full.lean#L51-L71) · [statement](../DFVS/Full.lean#L51-L53) · [proof](../DFVS/Full.lean#L54-L71) | [conclusion L95](conclusion.tex#L95), [conclusion L101](conclusion.tex#L101) |
| [`Recursive.algorithm`](../DFVS/Full.lean#L73-L74) | [conclusion L119](conclusion.tex#L119), [guide L103](guide.tex#L103) |
| [`Recursive.algorithm_spec`](../DFVS/Full.lean#L76-L90) · [statement](../DFVS/Full.lean#L76-L78) · [proof](../DFVS/Full.lean#L79-L90) | [conclusion L118](conclusion.tex#L118), [conclusion L127](conclusion.tex#L127), [guide L22](guide.tex#L22) |

### [Main](../DFVS/Main.lean)

| Lean declaration | Manuscript |
|---|---|
| [`dfvs`](../DFVS/Main.lean#L20-L21) | [guide L65](guide.tex#L65), [guide L103](guide.tex#L103), [main L137](main.tex#L137), [ram L65](ram.tex#L65), [ram L219](ram.tex#L219), [ram L223](ram.tex#L223), [ram L256](ram.tex#L256), [ram L273](ram.tex#L273) |
| [`proposition9`](../DFVS/Main.lean#L25-L37) · [statement](../DFVS/Main.lean#L25-L31) · [proof](../DFVS/Main.lean#L32-L37) | [algorithm L436](algorithm.tex#L436), [algorithm L446](algorithm.tex#L446), [guide L36](guide.tex#L36) |
| [`theorem1_explicit`](../DFVS/Main.lean#L40-L44) · [statement](../DFVS/Main.lean#L40-L42) · [proof](../DFVS/Main.lean#L43-L44) | [guide L18](guide.tex#L18), [main L153](main.tex#L153), [main L158](main.tex#L158) |
| [`theorem1`](../DFVS/Main.lean#L47-L51) · [statement](../DFVS/Main.lean#L47-L49) · [proof](../DFVS/Main.lean#L50-L51) | [guide L18](guide.tex#L18), [main L153](main.tex#L153), [main L158](main.tex#L158) |
| [`theorem2`](../DFVS/Main.lean#L55-L60) · [statement](../DFVS/Main.lean#L55-L57) · [proof](../DFVS/Main.lean#L58-L60) | [compression L379](compression.tex#L379), [guide L20](guide.tex#L20), [main L136](main.tex#L136), [main L145](main.tex#L145) |
| [`no_answer_iff`](../DFVS/Main.lean#L62-L68) · [statement](../DFVS/Main.lean#L62-L63) · [proof](../DFVS/Main.lean#L64-L68) | [guide L20](guide.tex#L20), [main L136](main.tex#L136), [main L145](main.tex#L145) |
| [`multigraph`](../DFVS/Main.lean#L71-L84) · [statement](../DFVS/Main.lean#L71-L74) · [proof](../DFVS/Main.lean#L75-L84) | [compression L292](compression.tex#L292), [compression L319](compression.tex#L319), [guide L20](guide.tex#L20) |
| [`dfas`](../DFVS/Main.lean#L87-L89) | [compression L378](compression.tex#L378), [guide L66](guide.tex#L66), [main L165](main.tex#L165) |
| [`corollary10`](../DFVS/Main.lean#L91-L116) · [statement](../DFVS/Main.lean#L91-L95) · [proof](../DFVS/Main.lean#L96-L116) | [compression L325](compression.tex#L325), [compression L338](compression.tex#L338), [guide L38](guide.tex#L38), [main L164](main.tex#L164), [main L171](main.tex#L171) |
| [`corollary10_coarse`](../DFVS/Main.lean#L118-L122) · [statement](../DFVS/Main.lean#L118-L119) · [proof](../DFVS/Main.lean#L120-L122) | [guide L38](guide.tex#L38), [main L164](main.tex#L164), [main L171](main.tex#L171) |
| [`Arcs.collectPair`](../DFVS/Main.lean#L143-L144) (private) | §10 |
| [`Arcs.collapse`](../DFVS/Main.lean#L148-L149) | [compression L297](compression.tex#L297) |
| [`Arcs.collectPair_spec`](../DFVS/Main.lean#L151-L167) (private) · [statement](../DFVS/Main.lean#L151-L155) · [proof](../DFVS/Main.lean#L156-L167) | §10 |
| [`Arcs.collapse_spec`](../DFVS/Main.lean#L169-L172) · [statement](../DFVS/Main.lean#L169-L171) · [proof](../DFVS/Main.lean#L172) | [compression L315](compression.tex#L315) |
| [`Arcs.collapse_all`](../DFVS/Main.lean#L176-L183) · [statement](../DFVS/Main.lean#L176-L178) · [proof](../DFVS/Main.lean#L179-L183) | [compression L317](compression.tex#L317) |
| [`dfvsMulti`](../DFVS/Main.lean#L193-L196) | [compression L297](compression.tex#L297), [compression L298](compression.tex#L298), [compression L306](compression.tex#L306), [guide L65](guide.tex#L65), [ram L66](ram.tex#L66) |
| [`dfvsMulti_eq`](../DFVS/Main.lean#L198-L202) · [statement](../DFVS/Main.lean#L198-L200) · [proof](../DFVS/Main.lean#L201-L202) | [compression L319](compression.tex#L319) |
| [`multigraph_scan`](../DFVS/Main.lean#L205-L217) · [statement](../DFVS/Main.lean#L205-L208) · [proof](../DFVS/Main.lean#L209-L217) | [compression L305](compression.tex#L305), [compression L312](compression.tex#L312) |
| [`multigraph_scan_coarse`](../DFVS/Main.lean#L219-L224) · [statement](../DFVS/Main.lean#L219-L221) · [proof](../DFVS/Main.lean#L222-L224) | [compression L305](compression.tex#L305), [compression L312](compression.tex#L312) |

## [11. Bounded-word programs](ram.tex)

### [RamInput](../DFVS/RamInput.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamInput.Input.mk`](../DFVS/RamInput.lean#L30) | §11 |
| [`RamInput.Input.mk.noConfusion`](../DFVS/RamInput.lean#L30) | §11 |
| [`RamInput.Input`](../DFVS/RamInput.lean#L30-L32) | [ram L28](ram.tex#L28) |
| [`RamInput.Input.casesOn`](../DFVS/RamInput.lean#L30-L32) | §11 |
| [`RamInput.Input.noConfusion`](../DFVS/RamInput.lean#L30-L32) | §11 |
| [`RamInput.Input.rec`](../DFVS/RamInput.lean#L30-L32) | §11 |
| [`RamInput.Input.recOn`](../DFVS/RamInput.lean#L30-L32) | §11 |
| [`RamInput.Input.src`](../DFVS/RamInput.lean#L31) | §11 |
| [`RamInput.Input.dst`](../DFVS/RamInput.lean#L32) | §11 |
| [`RamInput.Input.Ordered`](../DFVS/RamInput.lean#L34) | §11 |
| [`RamInput.Output.mk`](../DFVS/RamInput.lean#L37) | §11 |
| [`RamInput.Output.mk.noConfusion`](../DFVS/RamInput.lean#L37) | §11 |
| [`RamInput.Output`](../DFVS/RamInput.lean#L37-L40) | §11 |
| [`RamInput.Output.casesOn`](../DFVS/RamInput.lean#L37-L40) | §11 |
| [`RamInput.Output.noConfusion`](../DFVS/RamInput.lean#L37-L40) | §11 |
| [`RamInput.Output.rec`](../DFVS/RamInput.lean#L37-L40) | §11 |
| [`RamInput.Output.recOn`](../DFVS/RamInput.lean#L37-L40) | §11 |
| [`RamInput.Output.len`](../DFVS/RamInput.lean#L38) | §11 |
| [`RamInput.Output.src`](../DFVS/RamInput.lean#L39) | §11 |
| [`RamInput.Output.dst`](../DFVS/RamInput.lean#L40) | §11 |
| [`RamInput.PC`](../DFVS/RamInput.lean#L42-L44) | §11 |
| [`RamInput.PC.casesOn`](../DFVS/RamInput.lean#L42-L44) | §11 |
| [`RamInput.PC.ctorElim`](../DFVS/RamInput.lean#L42-L44) | §11 |
| [`RamInput.PC.noConfusion`](../DFVS/RamInput.lean#L42-L44) | §11 |
| [`RamInput.PC.rec`](../DFVS/RamInput.lean#L42-L44) | §11 |
| [`RamInput.PC.recOn`](../DFVS/RamInput.lean#L42-L44) | §11 |
| [`RamInput.PC.advance`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.advance.elim`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.bump`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.bump.elim`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.readMark`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.readMark.elim`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.start`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.start.elim`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.target`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.target.elim`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.writeDst`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.writeDst.elim`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.writeMark`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.writeMark.elim`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.writeSrc`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.PC.writeSrc.elim`](../DFVS/RamInput.lean#L43) | §11 |
| [`RamInput.instDecidableEqPC`](../DFVS/RamInput.lean#L44) | §11 |
| [`RamInput.instReprPC`](../DFVS/RamInput.lean#L44) | §11 |
| [`RamInput.instReprPC.repr`](../DFVS/RamInput.lean#L44) | §11 |
| [`RamInput.State.mk`](../DFVS/RamInput.lean#L46) | §11 |
| [`RamInput.State.mk.noConfusion`](../DFVS/RamInput.lean#L46) | §11 |
| [`RamInput.State`](../DFVS/RamInput.lean#L46-L54) | §11 |
| [`RamInput.State.casesOn`](../DFVS/RamInput.lean#L46-L54) | §11 |
| [`RamInput.State.noConfusion`](../DFVS/RamInput.lean#L46-L54) | §11 |
| [`RamInput.State.rec`](../DFVS/RamInput.lean#L46-L54) | §11 |
| [`RamInput.State.recOn`](../DFVS/RamInput.lean#L46-L54) | §11 |
| [`RamInput.State.pc`](../DFVS/RamInput.lean#L47) | §11 |
| [`RamInput.State.clear`](../DFVS/RamInput.lean#L48) | §11 |
| [`RamInput.State.pos`](../DFVS/RamInput.lean#L49) | §11 |
| [`RamInput.State.x`](../DFVS/RamInput.lean#L50) | §11 |
| [`RamInput.State.y`](../DFVS/RamInput.lean#L51) | §11 |
| [`RamInput.State.old`](../DFVS/RamInput.lean#L52) | §11 |
| [`RamInput.State.mark`](../DFVS/RamInput.lean#L53) | §11 |
| [`RamInput.State.out`](../DFVS/RamInput.lean#L54) | §11 |
| [`RamInput.boot`](../DFVS/RamInput.lean#L57-L58) | §11 |
| [`RamInput.dec`](../DFVS/RamInput.lean#L60) (private) | §11 |
| [`RamInput.inc`](../DFVS/RamInput.lean#L62) (private) | §11 |
| [`RamInput.inc_val`](../DFVS/RamInput.lean#L64-L65) (private) · [statement](../DFVS/RamInput.lean#L64) · [proof](../DFVS/RamInput.lean#L65) | §11 |
| [`RamInput.step`](../DFVS/RamInput.lean#L70-L93) | [ram L28](ram.tex#L28) |
| [`RamInput.Halted`](../DFVS/RamInput.lean#L95) | §11 |
| [`RamInput.step_halted`](../DFVS/RamInput.lean#L97-L98) · [statement](../DFVS/RamInput.lean#L97) · [proof](../DFVS/RamInput.lean#L98) | §11 |
| [`RamInput.ticks`](../DFVS/RamInput.lean#L100) | §11 |
| [`RamInput.run`](../DFVS/RamInput.lean#L102) | §11 |
| [`RamInput.Output.push`](../DFVS/RamInput.lean#L104-L105) (private) | §11 |
| [`RamInput.round`](../DFVS/RamInput.lean#L108-L121) (private) · [statement](../DFVS/RamInput.lean#L108-L116) · [proof](../DFVS/RamInput.lean#L117-L121) | [ram L50](ram.tex#L50) |
| [`RamInput.Output.pair`](../DFVS/RamInput.lean#L123) | §11 |
| [`RamInput.Output.graph`](../DFVS/RamInput.lean#L126-L127) | §11 |
| [`RamInput.Output.Simple`](../DFVS/RamInput.lean#L131-L133) | §11 |
| [`RamInput.Output.push_pair`](../DFVS/RamInput.lean#L135-L137) (private) · [statement](../DFVS/RamInput.lean#L135-L136) · [proof](../DFVS/RamInput.lean#L137) | §11 |
| [`RamInput.Output.push_graph`](../DFVS/RamInput.lean#L139-L152) (private) · [statement](../DFVS/RamInput.lean#L139-L140) · [proof](../DFVS/RamInput.lean#L141-L152) | §11 |
| [`RamInput.Output.push_simple`](../DFVS/RamInput.lean#L154-L169) (private) · [statement](../DFVS/RamInput.lean#L154-L155) · [proof](../DFVS/RamInput.lean#L156-L169) | §11 |
| [`RamInput.seen`](../DFVS/RamInput.lean#L171-L172) (private) | §11 |
| [`RamInput.seen_step`](../DFVS/RamInput.lean#L174-L184) (private) · [statement](../DFVS/RamInput.lean#L174-L175) · [proof](../DFVS/RamInput.lean#L176-L184) | §11 |
| [`RamInput.Marks`](../DFVS/RamInput.lean#L189-L191) (private) | §11 |
| [`RamInput.marks_step`](../DFVS/RamInput.lean#L193-L209) (private) · [statement](../DFVS/RamInput.lean#L193-L195) · [proof](../DFVS/RamInput.lean#L196-L209) | [ram L55](ram.tex#L55) |
| [`RamInput.clearing`](../DFVS/RamInput.lean#L213-L234) (private) · [statement](../DFVS/RamInput.lean#L213-L216) · [proof](../DFVS/RamInput.lean#L217-L234) | §11 |
| [`RamInput.Ready.mk`](../DFVS/RamInput.lean#L236) (private) | §11 |
| [`RamInput.Ready`](../DFVS/RamInput.lean#L236-L243) (private) | §11 |
| [`RamInput.Ready.casesOn`](../DFVS/RamInput.lean#L236-L243) (private) | §11 |
| [`RamInput.Ready.rec`](../DFVS/RamInput.lean#L236-L243) (private) | §11 |
| [`RamInput.Ready.recOn`](../DFVS/RamInput.lean#L236-L243) (private) | §11 |
| [`RamInput.Ready.pc`](../DFVS/RamInput.lean#L237) (private) | §11 |
| [`RamInput.Ready.clear`](../DFVS/RamInput.lean#L238) (private) | §11 |
| [`RamInput.Ready.pos`](../DFVS/RamInput.lean#L239) (private) | §11 |
| [`RamInput.Ready.capacity`](../DFVS/RamInput.lean#L240) (private) | §11 |
| [`RamInput.Ready.marks`](../DFVS/RamInput.lean#L241) (private) | §11 |
| [`RamInput.Ready.simple`](../DFVS/RamInput.lean#L242) (private) | §11 |
| [`RamInput.Ready.graph`](../DFVS/RamInput.lean#L243) (private) | §11 |
| [`RamInput.ready_zero`](../DFVS/RamInput.lean#L245-L254) (private) · [statement](../DFVS/RamInput.lean#L245-L246) · [proof](../DFVS/RamInput.lean#L247-L254) | §11 |
| [`RamInput.ready_round`](../DFVS/RamInput.lean#L256-L282) (private) · [statement](../DFVS/RamInput.lean#L256-L257) · [proof](../DFVS/RamInput.lean#L258-L282) | §11 |
| [`RamInput.ready_prefix`](../DFVS/RamInput.lean#L284-L290) (private) · [statement](../DFVS/RamInput.lean#L284-L285) · [proof](../DFVS/RamInput.lean#L286-L290) | §11 |
| [`RamInput.run_spec`](../DFVS/RamInput.lean#L294-L301) · [statement](../DFVS/RamInput.lean#L294-L296) · [proof](../DFVS/RamInput.lean#L297-L301) | [ram L37](ram.tex#L37), [ram L43](ram.tex#L43) |
| [`RamInput.PC.offset`](../DFVS/RamInput.lean#L303-L311) (private) | §11 |
| [`RamInput.elapsed`](../DFVS/RamInput.lean#L314) (private) | §11 |
| [`RamInput.elapsed_step`](../DFVS/RamInput.lean#L316-L326) (private) · [statement](../DFVS/RamInput.lean#L316-L317) · [proof](../DFVS/RamInput.lean#L318-L326) | §11 |
| [`RamInput.elapsed_iterate`](../DFVS/RamInput.lean#L328-L334) (private) · [statement](../DFVS/RamInput.lean#L328-L329) · [proof](../DFVS/RamInput.lean#L330-L334) | §11 |
| [`RamInput.halted_iff`](../DFVS/RamInput.lean#L338-L350) · [statement](../DFVS/RamInput.lean#L338-L339) · [proof](../DFVS/RamInput.lean#L340-L350) | [ram L37](ram.tex#L37), [ram L43](ram.tex#L43) |
| [`RamInput.solve`](../DFVS/RamInput.lean#L356-L358) | §11 |
| [`RamInput.solve_eq`](../DFVS/RamInput.lean#L362-L367) · [statement](../DFVS/RamInput.lean#L362-L364) · [proof](../DFVS/RamInput.lean#L365-L367) | [ram L64](ram.tex#L64), [ram L70](ram.tex#L70) |
| [`RamInput.solve_spec`](../DFVS/RamInput.lean#L371-L384) · [statement](../DFVS/RamInput.lean#L371-L373) · [proof](../DFVS/RamInput.lean#L374-L384) | [ram L64](ram.tex#L64), [ram L70](ram.tex#L70) |

### [RamRows](../DFVS/RamRows.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamCycle.Input.mk`](../DFVS/RamRows.lean#L12) | §11 |
| [`RamCycle.Input.mk.noConfusion`](../DFVS/RamRows.lean#L12) | §11 |
| [`RamCycle.Input`](../DFVS/RamRows.lean#L12-L15) | [ramcycle L8](ramcycle.tex#L8) |
| [`RamCycle.Input.casesOn`](../DFVS/RamRows.lean#L12-L15) | §11 |
| [`RamCycle.Input.noConfusion`](../DFVS/RamRows.lean#L12-L15) | §11 |
| [`RamCycle.Input.rec`](../DFVS/RamRows.lean#L12-L15) | §11 |
| [`RamCycle.Input.recOn`](../DFVS/RamRows.lean#L12-L15) | §11 |
| [`RamCycle.Input.deg`](../DFVS/RamRows.lean#L13) | §11 |
| [`RamCycle.Input.adj`](../DFVS/RamRows.lean#L14) | §11 |
| [`RamCycle.Input.deleted`](../DFVS/RamRows.lean#L15) | §11 |
| [`RamCycle.Input.arcs`](../DFVS/RamRows.lean#L19) | §11 |
| [`RamCycle.Input.graph`](../DFVS/RamRows.lean#L21-L22) | §11 |
| [`RamCycle.instDecidableRelFinGraph`](../DFVS/RamRows.lean#L24-L26) | §11 |
| [`RamCycle.Input.removed`](../DFVS/RamRows.lean#L28-L29) | §11 |
| [`RamCycle.Input.survives`](../DFVS/RamRows.lean#L31-L32) · [statement](../DFVS/RamRows.lean#L31-L32) · [proof](../DFVS/RamRows.lean#L32) | §11 |
| [`RamCycle.Input.degree_le`](../DFVS/RamRows.lean#L34-L35) · [statement](../DFVS/RamRows.lean#L34) · [proof](../DFVS/RamRows.lean#L35) | §11 |

### [RamLayout](../DFVS/RamLayout.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamCycle.rowBase`](../DFVS/RamLayout.lean#L19-L20) | §11 |
| [`RamCycle.row_end_le`](../DFVS/RamLayout.lean#L24-L33) (private) · [statement](../DFVS/RamLayout.lean#L24-L26) · [proof](../DFVS/RamLayout.lean#L27-L33) | §11 |
| [`RamCycle.row_before`](../DFVS/RamLayout.lean#L35-L37) (private) · [statement](../DFVS/RamLayout.lean#L35-L36) · [proof](../DFVS/RamLayout.lean#L37) | §11 |
| [`RamCycle.rowAddress`](../DFVS/RamLayout.lean#L41-L44) | §11 |
| [`RamCycle.rowAddress_bijective`](../DFVS/RamLayout.lean#L46-L58) · [statement](../DFVS/RamLayout.lean#L46-L47) · [proof](../DFVS/RamLayout.lean#L48-L58) | [ramcycle L20](ramcycle.tex#L20), [ramcycle L26](ramcycle.tex#L26) |
| [`RamCycle.Packed.mk`](../DFVS/RamLayout.lean#L62) | §11 |
| [`RamCycle.Packed.mk.noConfusion`](../DFVS/RamLayout.lean#L62) | §11 |
| [`RamCycle.Packed`](../DFVS/RamLayout.lean#L62-L67) | [ramcycle L8](ramcycle.tex#L8) |
| [`RamCycle.Packed.casesOn`](../DFVS/RamLayout.lean#L62-L67) | §11 |
| [`RamCycle.Packed.noConfusion`](../DFVS/RamLayout.lean#L62-L67) | §11 |
| [`RamCycle.Packed.rec`](../DFVS/RamLayout.lean#L62-L67) | §11 |
| [`RamCycle.Packed.recOn`](../DFVS/RamLayout.lean#L62-L67) | §11 |
| [`RamCycle.Packed.deg`](../DFVS/RamLayout.lean#L63) | §11 |
| [`RamCycle.Packed.base`](../DFVS/RamLayout.lean#L64) | §11 |
| [`RamCycle.Packed.dst`](../DFVS/RamLayout.lean#L65) | §11 |
| [`RamCycle.Packed.total`](../DFVS/RamLayout.lean#L66) | §11 |
| [`RamCycle.Packed.base_eq`](../DFVS/RamLayout.lean#L67) | §11 |
| [`RamCycle.Packed.address_lt`](../DFVS/RamLayout.lean#L74-L77) · [statement](../DFVS/RamLayout.lean#L74-L75) · [proof](../DFVS/RamLayout.lean#L76-L77) | §11 |
| [`RamCycle.Packed.address`](../DFVS/RamLayout.lean#L80-L81) | §11 |
| [`RamCycle.Packed.address_bijective`](../DFVS/RamLayout.lean#L83-L91) · [statement](../DFVS/RamLayout.lean#L83-L84) · [proof](../DFVS/RamLayout.lean#L85-L91) | §11 |
| [`RamCycle.Packed.read`](../DFVS/RamLayout.lean#L93-L94) | §11 |
| [`RamCycle.Packed.rows`](../DFVS/RamLayout.lean#L96-L97) | §11 |
| [`RamCycle.Packed.rows_arcs`](../DFVS/RamLayout.lean#L99-L100) · [statement](../DFVS/RamLayout.lean#L99) · [proof](../DFVS/RamLayout.lean#L100) | §11 |
| [`RamCycle.Packed.rows_adj`](../DFVS/RamLayout.lean#L102-L103) · [statement](../DFVS/RamLayout.lean#L102-L103) · [proof](../DFVS/RamLayout.lean#L103) | [ramcycle L17](ramcycle.tex#L17) |
| [`RamCycle.packed_exists`](../DFVS/RamLayout.lean#L110-L126) · [statement](../DFVS/RamLayout.lean#L110) · [proof](../DFVS/RamLayout.lean#L111-L126) | [ramcycle L20](ramcycle.tex#L20), [ramcycle L26](ramcycle.tex#L26) |

### [RamCycle](../DFVS/RamCycle.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamCycle.State.mk`](../DFVS/RamCycle.lean#L25) | §11 |
| [`RamCycle.State.mk.noConfusion`](../DFVS/RamCycle.lean#L25) | §11 |
| [`RamCycle.State`](../DFVS/RamCycle.lean#L25-L31) | [ramcycle L34](ramcycle.tex#L34) |
| [`RamCycle.State.casesOn`](../DFVS/RamCycle.lean#L25-L31) | §11 |
| [`RamCycle.State.noConfusion`](../DFVS/RamCycle.lean#L25-L31) | §11 |
| [`RamCycle.State.rec`](../DFVS/RamCycle.lean#L25-L31) | §11 |
| [`RamCycle.State.recOn`](../DFVS/RamCycle.lean#L25-L31) | §11 |
| [`RamCycle.State.root`](../DFVS/RamCycle.lean#L26) | §11 |
| [`RamCycle.State.top`](../DFVS/RamCycle.lean#L27) | §11 |
| [`RamCycle.State.parent`](../DFVS/RamCycle.lean#L28) | §11 |
| [`RamCycle.State.grey`](../DFVS/RamCycle.lean#L29) | §11 |
| [`RamCycle.State.black`](../DFVS/RamCycle.lean#L30) | §11 |
| [`RamCycle.State.cursor`](../DFVS/RamCycle.lean#L31) | §11 |
| [`RamCycle.blank`](../DFVS/RamCycle.lean#L33-L34) | §11 |
| [`RamCycle.State.skip`](../DFVS/RamCycle.lean#L36) | §11 |
| [`RamCycle.State.advance`](../DFVS/RamCycle.lean#L38-L39) | §11 |
| [`RamCycle.State.push`](../DFVS/RamCycle.lean#L41-L45) | §11 |
| [`RamCycle.State.pop`](../DFVS/RamCycle.lean#L47-L51) | §11 |
| [`RamCycle.step`](../DFVS/RamCycle.lean#L60-L73) | [ramcycle L34](ramcycle.tex#L34) |
| [`RamCycle.execute`](../DFVS/RamCycle.lean#L76-L81) | §11 |
| [`RamCycle.limit`](../DFVS/RamCycle.lean#L83) | §11 |
| [`RamCycle.runFor`](../DFVS/RamCycle.lean#L88-L90) | [ramcycle L56](ramcycle.tex#L56) |
| [`RamCycle.run`](../DFVS/RamCycle.lean#L93) | §11 |
| [`RamCycle.Live`](../DFVS/RamCycle.lean#L95) | §11 |
| [`RamCycle.Stack`](../DFVS/RamCycle.lean#L99-L105) | §11 |
| [`RamCycle.Stack.casesOn`](../DFVS/RamCycle.lean#L99-L105) | §11 |
| [`RamCycle.Stack.rec`](../DFVS/RamCycle.lean#L99-L105) | §11 |
| [`RamCycle.Stack.recOn`](../DFVS/RamCycle.lean#L99-L105) | §11 |
| [`RamCycle.Stack.nil`](../DFVS/RamCycle.lean#L101) | §11 |
| [`RamCycle.Stack.cons`](../DFVS/RamCycle.lean#L102-L105) | §11 |
| [`RamCycle.Stack.empty`](../DFVS/RamCycle.lean#L110-L112) · [statement](../DFVS/RamCycle.lean#L110) · [proof](../DFVS/RamCycle.lean#L111-L112) | §11 |
| [`RamCycle.Stack.head`](../DFVS/RamCycle.lean#L114-L116) · [statement](../DFVS/RamCycle.lean#L114) · [proof](../DFVS/RamCycle.lean#L115-L116) | §11 |
| [`RamCycle.Stack.rest`](../DFVS/RamCycle.lean#L118-L125) · [statement](../DFVS/RamCycle.lean#L118-L119) · [proof](../DFVS/RamCycle.lean#L120-L125) | §11 |
| [`RamCycle.Stack.change_parent`](../DFVS/RamCycle.lean#L127-L135) · [statement](../DFVS/RamCycle.lean#L127-L128) · [proof](../DFVS/RamCycle.lean#L129-L135) | §11 |
| [`RamCycle.Stack.path`](../DFVS/RamCycle.lean#L137-L150) · [statement](../DFVS/RamCycle.lean#L137-L138) · [proof](../DFVS/RamCycle.lean#L139-L150) | [ramcycle L82](ramcycle.tex#L82) |
| [`RamCycle.Valid.mk`](../DFVS/RamCycle.lean#L156) | §11 |
| [`RamCycle.Valid`](../DFVS/RamCycle.lean#L156-L166) | [ramcycle L69](ramcycle.tex#L69) |
| [`RamCycle.Valid.casesOn`](../DFVS/RamCycle.lean#L156-L166) | §11 |
| [`RamCycle.Valid.rec`](../DFVS/RamCycle.lean#L156-L166) | §11 |
| [`RamCycle.Valid.recOn`](../DFVS/RamCycle.lean#L156-L166) | §11 |
| [`RamCycle.Valid.root`](../DFVS/RamCycle.lean#L157) | §11 |
| [`RamCycle.Valid.cur`](../DFVS/RamCycle.lean#L158) | §11 |
| [`RamCycle.Valid.stack`](../DFVS/RamCycle.lean#L159) | §11 |
| [`RamCycle.Valid.separate`](../DFVS/RamCycle.lean#L160) | §11 |
| [`RamCycle.Valid.seen`](../DFVS/RamCycle.lean#L161) | §11 |
| [`RamCycle.Valid.live`](../DFVS/RamCycle.lean#L162) | §11 |
| [`RamCycle.Valid.closed`](../DFVS/RamCycle.lean#L163) | §11 |
| [`RamCycle.Valid.safe`](../DFVS/RamCycle.lean#L164) | §11 |
| [`RamCycle.Valid.scanned`](../DFVS/RamCycle.lean#L165) | §11 |
| [`RamCycle.valid_blank`](../DFVS/RamCycle.lean#L168-L169) · [statement](../DFVS/RamCycle.lean#L168) · [proof](../DFVS/RamCycle.lean#L169) | §11 |
| [`RamCycle.Valid.skip`](../DFVS/RamCycle.lean#L175-L185) · [statement](../DFVS/RamCycle.lean#L175-L177) · [proof](../DFVS/RamCycle.lean#L178-L185) | §11 |
| [`RamCycle.Valid.advance`](../DFVS/RamCycle.lean#L187-L207) · [statement](../DFVS/RamCycle.lean#L187-L190) · [proof](../DFVS/RamCycle.lean#L191-L207) | §11 |
| [`RamCycle.Valid.push`](../DFVS/RamCycle.lean#L209-L226) · [statement](../DFVS/RamCycle.lean#L209-L211) · [proof](../DFVS/RamCycle.lean#L212-L226) | §11 |
| [`RamCycle.Valid.pop`](../DFVS/RamCycle.lean#L228-L270) · [statement](../DFVS/RamCycle.lean#L228-L229) · [proof](../DFVS/RamCycle.lean#L230-L270) | [ramcycle L89](ramcycle.tex#L89) |
| [`RamCycle.Valid.finish`](../DFVS/RamCycle.lean#L272-L274) · [statement](../DFVS/RamCycle.lean#L272) · [proof](../DFVS/RamCycle.lean#L273-L274) | §11 |
| [`RamCycle.Valid.back`](../DFVS/RamCycle.lean#L276-L280) · [statement](../DFVS/RamCycle.lean#L276-L277) · [proof](../DFVS/RamCycle.lean#L278-L280) | §11 |
| [`RamCycle.cell`](../DFVS/RamCycle.lean#L286-L287) | §11 |
| [`RamCycle.potential`](../DFVS/RamCycle.lean#L289-L290) | [ramcycle L94](ramcycle.tex#L94) |
| [`RamCycle.initial`](../DFVS/RamCycle.lean#L292-L294) · [statement](../DFVS/RamCycle.lean#L292) · [proof](../DFVS/RamCycle.lean#L293-L294) | §11 |
| [`RamCycle.decrease_cell`](../DFVS/RamCycle.lean#L296-L305) · [statement](../DFVS/RamCycle.lean#L296-L298) · [proof](../DFVS/RamCycle.lean#L299-L305) | §11 |
| [`RamCycle.skip_lt`](../DFVS/RamCycle.lean#L307-L311) · [statement](../DFVS/RamCycle.lean#L307-L308) · [proof](../DFVS/RamCycle.lean#L309-L311) | §11 |
| [`RamCycle.advance_lt`](../DFVS/RamCycle.lean#L313-L322) · [statement](../DFVS/RamCycle.lean#L313-L314) · [proof](../DFVS/RamCycle.lean#L315-L322) | §11 |
| [`RamCycle.push_lt`](../DFVS/RamCycle.lean#L324-L330) · [statement](../DFVS/RamCycle.lean#L324-L325) · [proof](../DFVS/RamCycle.lean#L326-L330) | §11 |
| [`RamCycle.pop_lt`](../DFVS/RamCycle.lean#L332-L343) · [statement](../DFVS/RamCycle.lean#L332-L333) · [proof](../DFVS/RamCycle.lean#L334-L343) | §11 |
| [`RamCycle.Answer`](../DFVS/RamCycle.lean#L345-L347) | §11 |
| [`RamCycle.Progress`](../DFVS/RamCycle.lean#L349-L351) | §11 |
| [`RamCycle.Valid.progress`](../DFVS/RamCycle.lean#L353-L388) · [statement](../DFVS/RamCycle.lean#L353) · [proof](../DFVS/RamCycle.lean#L354-L388) | [ramcycle L69](ramcycle.tex#L69) |
| [`RamCycle.Runs`](../DFVS/RamCycle.lean#L392-L394) | §11 |
| [`RamCycle.Runs.casesOn`](../DFVS/RamCycle.lean#L392-L394) | §11 |
| [`RamCycle.Runs.rec`](../DFVS/RamCycle.lean#L392-L394) | §11 |
| [`RamCycle.Runs.recOn`](../DFVS/RamCycle.lean#L392-L394) | §11 |
| [`RamCycle.Runs.halt`](../DFVS/RamCycle.lean#L393) | §11 |
| [`RamCycle.Runs.more`](../DFVS/RamCycle.lean#L394) | §11 |
| [`RamCycle.execute_spec`](../DFVS/RamCycle.lean#L396-L416) · [statement](../DFVS/RamCycle.lean#L396-L398) · [proof](../DFVS/RamCycle.lean#L399-L416) | [ramcycle L99](ramcycle.tex#L99) |
| [`RamCycle.run_trace`](../DFVS/RamCycle.lean#L418-L421) · [statement](../DFVS/RamCycle.lean#L418-L419) · [proof](../DFVS/RamCycle.lean#L420-L421) | §11 |
| [`RamCycle.run_spec`](../DFVS/RamCycle.lean#L423-L438) · [statement](../DFVS/RamCycle.lean#L423-L426) · [proof](../DFVS/RamCycle.lean#L427-L438) | §11 |
| [`RamCycle.runFor_spec`](../DFVS/RamCycle.lean#L440-L445) · [statement](../DFVS/RamCycle.lean#L440-L443) · [proof](../DFVS/RamCycle.lean#L444-L445) | [ramcycle L61](ramcycle.tex#L61), [ramcycle L68](ramcycle.tex#L68) |
| [`RamCycle.tick`](../DFVS/RamCycle.lean#L454-L456) | §11 |
| [`RamCycle.Runs.first`](../DFVS/RamCycle.lean#L458-L473) · [statement](../DFVS/RamCycle.lean#L458-L460) · [proof](../DFVS/RamCycle.lean#L461-L473) | [ramcycle L103](ramcycle.tex#L103) |
| [`RamCycle.runFor_trace`](../DFVS/RamCycle.lean#L475-L480) · [statement](../DFVS/RamCycle.lean#L475-L478) · [proof](../DFVS/RamCycle.lean#L479-L480) | [ramcycle L61](ramcycle.tex#L61), [ramcycle L68](ramcycle.tex#L68) |
| [`RamCycle.tick_valid`](../DFVS/RamCycle.lean#L482-L498) · [statement](../DFVS/RamCycle.lean#L482-L483) · [proof](../DFVS/RamCycle.lean#L484-L498) | §11 |
| [`RamCycle.tick_bounds`](../DFVS/RamCycle.lean#L500-L503) · [statement](../DFVS/RamCycle.lean#L500-L501) · [proof](../DFVS/RamCycle.lean#L502-L503) | [ramcycle L107](ramcycle.tex#L107), [ramcycle L113](ramcycle.tex#L113) |
| [`RamCycle.Init`](../DFVS/RamCycle.lean#L511) | §11 |
| [`RamCycle.boot`](../DFVS/RamCycle.lean#L513) | §11 |
| [`RamCycle.State.clear`](../DFVS/RamCycle.lean#L515-L520) | §11 |
| [`RamCycle.clearTick`](../DFVS/RamCycle.lean#L522-L526) | §11 |
| [`RamCycle.Ready`](../DFVS/RamCycle.lean#L528-L531) (private) | §11 |
| [`RamCycle.Ready.next`](../DFVS/RamCycle.lean#L533-L540) (private) · [statement](../DFVS/RamCycle.lean#L533-L534) · [proof](../DFVS/RamCycle.lean#L535-L540) | §11 |
| [`RamCycle.Ready.done`](../DFVS/RamCycle.lean#L542-L549) (private) · [statement](../DFVS/RamCycle.lean#L542) · [proof](../DFVS/RamCycle.lean#L543-L549) | §11 |
| [`RamCycle.Ready.iterate`](../DFVS/RamCycle.lean#L551-L564) (private) · [statement](../DFVS/RamCycle.lean#L551-L552) · [proof](../DFVS/RamCycle.lean#L553-L564) | §11 |
| [`RamCycle.clear_spec`](../DFVS/RamCycle.lean#L566-L568) · [statement](../DFVS/RamCycle.lean#L566-L567) · [proof](../DFVS/RamCycle.lean#L568) | [ramcycle L121](ramcycle.tex#L121) |
| [`RamCycle.clear_bounds`](../DFVS/RamCycle.lean#L571-L585) · [statement](../DFVS/RamCycle.lean#L571-L573) · [proof](../DFVS/RamCycle.lean#L574-L585) | §11 |
| [`RamCycle.initialized_trace`](../DFVS/RamCycle.lean#L590-L600) · [statement](../DFVS/RamCycle.lean#L590-L595) · [proof](../DFVS/RamCycle.lean#L596-L600) | [ramcycle L107](ramcycle.tex#L107), [ramcycle L113](ramcycle.tex#L113) |

### [RamReach](../DFVS/RamReach.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamReach.Ptr`](../DFVS/RamReach.lean#L26) | §11 |
| [`RamReach.Input.mk`](../DFVS/RamReach.lean#L30) | §11 |
| [`RamReach.Input.mk.noConfusion`](../DFVS/RamReach.lean#L30) | §11 |
| [`RamReach.Input`](../DFVS/RamReach.lean#L30-L35) | [ramreach L7](ramreach.tex#L7) |
| [`RamReach.Input.casesOn`](../DFVS/RamReach.lean#L30-L35) | §11 |
| [`RamReach.Input.noConfusion`](../DFVS/RamReach.lean#L30-L35) | §11 |
| [`RamReach.Input.rec`](../DFVS/RamReach.lean#L30-L35) | §11 |
| [`RamReach.Input.recOn`](../DFVS/RamReach.lean#L30-L35) | §11 |
| [`RamReach.Input.seed`](../DFVS/RamReach.lean#L31) | §11 |
| [`RamReach.Input.row`](../DFVS/RamReach.lean#L32) | §11 |
| [`RamReach.Input.next`](../DFVS/RamReach.lean#L33) | §11 |
| [`RamReach.Input.dest`](../DFVS/RamReach.lean#L34) | §11 |
| [`RamReach.Input.gone`](../DFVS/RamReach.lean#L35) | §11 |
| [`RamReach.Work.mk`](../DFVS/RamReach.lean#L38) | §11 |
| [`RamReach.Work.mk.noConfusion`](../DFVS/RamReach.lean#L38) | §11 |
| [`RamReach.Work`](../DFVS/RamReach.lean#L38-L41) | [ramreach L7](ramreach.tex#L7) |
| [`RamReach.Work.casesOn`](../DFVS/RamReach.lean#L38-L41) | §11 |
| [`RamReach.Work.noConfusion`](../DFVS/RamReach.lean#L38-L41) | §11 |
| [`RamReach.Work.rec`](../DFVS/RamReach.lean#L38-L41) | §11 |
| [`RamReach.Work.recOn`](../DFVS/RamReach.lean#L38-L41) | §11 |
| [`RamReach.Work.mark`](../DFVS/RamReach.lean#L39) | §11 |
| [`RamReach.Work.link`](../DFVS/RamReach.lean#L40) | §11 |
| [`RamReach.Work.top`](../DFVS/RamReach.lean#L41) | §11 |
| [`RamReach.Resume`](../DFVS/RamReach.lean#L45-L47) | §11 |
| [`RamReach.Resume.casesOn`](../DFVS/RamReach.lean#L45-L47) | §11 |
| [`RamReach.Resume.ctorElim`](../DFVS/RamReach.lean#L45-L47) | §11 |
| [`RamReach.Resume.noConfusion`](../DFVS/RamReach.lean#L45-L47) | §11 |
| [`RamReach.Resume.rec`](../DFVS/RamReach.lean#L45-L47) | §11 |
| [`RamReach.Resume.recOn`](../DFVS/RamReach.lean#L45-L47) | §11 |
| [`RamReach.Resume.stack`](../DFVS/RamReach.lean#L46) | §11 |
| [`RamReach.Resume.stack.elim`](../DFVS/RamReach.lean#L46) | §11 |
| [`RamReach.Resume.seeds`](../DFVS/RamReach.lean#L47) | §11 |
| [`RamReach.Resume.seeds.elim`](../DFVS/RamReach.lean#L47) | §11 |
| [`RamReach.Resume.seeds.noConfusion`](../DFVS/RamReach.lean#L47) | §11 |
| [`RamReach.PC`](../DFVS/RamReach.lean#L51-L72) | [ramreach L33](ramreach.tex#L33) |
| [`RamReach.PC.casesOn`](../DFVS/RamReach.lean#L51-L72) | §11 |
| [`RamReach.PC.ctorElim`](../DFVS/RamReach.lean#L51-L72) | §11 |
| [`RamReach.PC.noConfusion`](../DFVS/RamReach.lean#L51-L72) | §11 |
| [`RamReach.PC.rec`](../DFVS/RamReach.lean#L51-L72) | §11 |
| [`RamReach.PC.recOn`](../DFVS/RamReach.lean#L51-L72) | §11 |
| [`RamReach.PC.reset`](../DFVS/RamReach.lean#L52) | §11 |
| [`RamReach.PC.reset.elim`](../DFVS/RamReach.lean#L52) | §11 |
| [`RamReach.PC.reset.noConfusion`](../DFVS/RamReach.lean#L52) | §11 |
| [`RamReach.PC.clear`](../DFVS/RamReach.lean#L53) | §11 |
| [`RamReach.PC.clear.elim`](../DFVS/RamReach.lean#L53) | §11 |
| [`RamReach.PC.clear.noConfusion`](../DFVS/RamReach.lean#L53) | §11 |
| [`RamReach.PC.start`](../DFVS/RamReach.lean#L54) | §11 |
| [`RamReach.PC.start.elim`](../DFVS/RamReach.lean#L54) | §11 |
| [`RamReach.PC.start.noConfusion`](../DFVS/RamReach.lean#L54) | §11 |
| [`RamReach.PC.seed`](../DFVS/RamReach.lean#L55) | §11 |
| [`RamReach.PC.seed.elim`](../DFVS/RamReach.lean#L55) | §11 |
| [`RamReach.PC.seed.noConfusion`](../DFVS/RamReach.lean#L55) | §11 |
| [`RamReach.PC.seedRead`](../DFVS/RamReach.lean#L56) | §11 |
| [`RamReach.PC.seedRead.elim`](../DFVS/RamReach.lean#L56) | §11 |
| [`RamReach.PC.seedRead.noConfusion`](../DFVS/RamReach.lean#L56) | §11 |
| [`RamReach.PC.seedNext`](../DFVS/RamReach.lean#L57) | §11 |
| [`RamReach.PC.seedNext.elim`](../DFVS/RamReach.lean#L57) | §11 |
| [`RamReach.PC.seedNext.noConfusion`](../DFVS/RamReach.lean#L57) | §11 |
| [`RamReach.PC.seedTest`](../DFVS/RamReach.lean#L58) | §11 |
| [`RamReach.PC.seedTest.elim`](../DFVS/RamReach.lean#L58) | §11 |
| [`RamReach.PC.seedTest.noConfusion`](../DFVS/RamReach.lean#L58) | §11 |
| [`RamReach.PC.seedRow`](../DFVS/RamReach.lean#L59) | §11 |
| [`RamReach.PC.seedRow.elim`](../DFVS/RamReach.lean#L59) | §11 |
| [`RamReach.PC.seedRow.noConfusion`](../DFVS/RamReach.lean#L59) | §11 |
| [`RamReach.PC.scan`](../DFVS/RamReach.lean#L60) | §11 |
| [`RamReach.PC.scan.elim`](../DFVS/RamReach.lean#L60) | §11 |
| [`RamReach.PC.scan.noConfusion`](../DFVS/RamReach.lean#L60) | §11 |
| [`RamReach.PC.fetch`](../DFVS/RamReach.lean#L61) | §11 |
| [`RamReach.PC.fetch.elim`](../DFVS/RamReach.lean#L61) | §11 |
| [`RamReach.PC.fetch.noConfusion`](../DFVS/RamReach.lean#L61) | §11 |
| [`RamReach.PC.testGone`](../DFVS/RamReach.lean#L62) | §11 |
| [`RamReach.PC.testGone.elim`](../DFVS/RamReach.lean#L62) | §11 |
| [`RamReach.PC.testGone.noConfusion`](../DFVS/RamReach.lean#L62) | §11 |
| [`RamReach.PC.testMark`](../DFVS/RamReach.lean#L63) | §11 |
| [`RamReach.PC.testMark.elim`](../DFVS/RamReach.lean#L63) | §11 |
| [`RamReach.PC.testMark.noConfusion`](../DFVS/RamReach.lean#L63) | §11 |
| [`RamReach.PC.setMark`](../DFVS/RamReach.lean#L64) | §11 |
| [`RamReach.PC.setMark.elim`](../DFVS/RamReach.lean#L64) | §11 |
| [`RamReach.PC.setMark.noConfusion`](../DFVS/RamReach.lean#L64) | §11 |
| [`RamReach.PC.setLink`](../DFVS/RamReach.lean#L65) | §11 |
| [`RamReach.PC.setLink.elim`](../DFVS/RamReach.lean#L65) | §11 |
| [`RamReach.PC.setLink.noConfusion`](../DFVS/RamReach.lean#L65) | §11 |
| [`RamReach.PC.setTop`](../DFVS/RamReach.lean#L66) | §11 |
| [`RamReach.PC.setTop.elim`](../DFVS/RamReach.lean#L66) | §11 |
| [`RamReach.PC.setTop.noConfusion`](../DFVS/RamReach.lean#L66) | §11 |
| [`RamReach.PC.advance`](../DFVS/RamReach.lean#L67) | §11 |
| [`RamReach.PC.advance.elim`](../DFVS/RamReach.lean#L67) | §11 |
| [`RamReach.PC.advance.noConfusion`](../DFVS/RamReach.lean#L67) | §11 |
| [`RamReach.PC.resume`](../DFVS/RamReach.lean#L68) | §11 |
| [`RamReach.PC.resume.elim`](../DFVS/RamReach.lean#L68) | §11 |
| [`RamReach.PC.resume.noConfusion`](../DFVS/RamReach.lean#L68) | §11 |
| [`RamReach.PC.pop`](../DFVS/RamReach.lean#L69) | §11 |
| [`RamReach.PC.pop.elim`](../DFVS/RamReach.lean#L69) | §11 |
| [`RamReach.PC.unlink`](../DFVS/RamReach.lean#L70) | §11 |
| [`RamReach.PC.unlink.elim`](../DFVS/RamReach.lean#L70) | §11 |
| [`RamReach.PC.unlink.noConfusion`](../DFVS/RamReach.lean#L70) | §11 |
| [`RamReach.PC.row`](../DFVS/RamReach.lean#L71) | §11 |
| [`RamReach.PC.row.elim`](../DFVS/RamReach.lean#L71) | §11 |
| [`RamReach.PC.row.noConfusion`](../DFVS/RamReach.lean#L71) | §11 |
| [`RamReach.PC.halt`](../DFVS/RamReach.lean#L72) | §11 |
| [`RamReach.PC.halt.elim`](../DFVS/RamReach.lean#L72) | §11 |
| [`RamReach.Config`](../DFVS/RamReach.lean#L74) | §11 |
| [`RamReach.step`](../DFVS/RamReach.lean#L79-L107) | [ramreach L33](ramreach.tex#L33) |
| [`RamReach.Chain`](../DFVS/RamReach.lean#L111-L114) | §11 |
| [`RamReach.Chain.casesOn`](../DFVS/RamReach.lean#L111-L114) | §11 |
| [`RamReach.Chain.rec`](../DFVS/RamReach.lean#L111-L114) | §11 |
| [`RamReach.Chain.recOn`](../DFVS/RamReach.lean#L111-L114) | §11 |
| [`RamReach.Chain.nil`](../DFVS/RamReach.lean#L112) | §11 |
| [`RamReach.Chain.cons`](../DFVS/RamReach.lean#L113-L114) | §11 |
| [`RamReach.Represents.mk`](../DFVS/RamReach.lean#L116) | §11 |
| [`RamReach.Represents`](../DFVS/RamReach.lean#L116-L120) | §11 |
| [`RamReach.Represents.casesOn`](../DFVS/RamReach.lean#L116-L120) | §11 |
| [`RamReach.Represents.rec`](../DFVS/RamReach.lean#L116-L120) | §11 |
| [`RamReach.Represents.recOn`](../DFVS/RamReach.lean#L116-L120) | §11 |
| [`RamReach.Represents.seed`](../DFVS/RamReach.lean#L118) | §11 |
| [`RamReach.Represents.row`](../DFVS/RamReach.lean#L119) | §11 |
| [`RamReach.Represents.gone`](../DFVS/RamReach.lean#L120) | §11 |
| [`RamReach.Stack`](../DFVS/RamReach.lean#L122-L125) (private) | §11 |
| [`RamReach.Stack.casesOn`](../DFVS/RamReach.lean#L122-L125) (private) | §11 |
| [`RamReach.Stack.rec`](../DFVS/RamReach.lean#L122-L125) (private) | §11 |
| [`RamReach.Stack.recOn`](../DFVS/RamReach.lean#L122-L125) (private) | §11 |
| [`RamReach.Stack.nil`](../DFVS/RamReach.lean#L123) (private) | §11 |
| [`RamReach.Stack.cons`](../DFVS/RamReach.lean#L124-L125) (private) | §11 |
| [`RamReach.Matches.mk`](../DFVS/RamReach.lean#L127) (private) | §11 |
| [`RamReach.Matches`](../DFVS/RamReach.lean#L127-L129) (private) | §11 |
| [`RamReach.Matches.casesOn`](../DFVS/RamReach.lean#L127-L129) (private) | §11 |
| [`RamReach.Matches.rec`](../DFVS/RamReach.lean#L127-L129) (private) | §11 |
| [`RamReach.Matches.recOn`](../DFVS/RamReach.lean#L127-L129) (private) | §11 |
| [`RamReach.Matches.marks`](../DFVS/RamReach.lean#L128) (private) | §11 |
| [`RamReach.Matches.stack`](../DFVS/RamReach.lean#L129) (private) | §11 |
| [`RamReach.Within`](../DFVS/RamReach.lean#L131-L132) (private) | §11 |
| [`RamReach.Within.refl`](../DFVS/RamReach.lean#L138-L139) (private) · [statement](../DFVS/RamReach.lean#L138) · [proof](../DFVS/RamReach.lean#L139) | §11 |
| [`RamReach.Within.tick`](../DFVS/RamReach.lean#L141-L143) (private) · [statement](../DFVS/RamReach.lean#L141) · [proof](../DFVS/RamReach.lean#L142-L143) | §11 |
| [`RamReach.Within.trans`](../DFVS/RamReach.lean#L145-L149) (private) · [statement](../DFVS/RamReach.lean#L145-L146) · [proof](../DFVS/RamReach.lean#L147-L149) | §11 |
| [`RamReach.Within.mono`](../DFVS/RamReach.lean#L151-L153) (private) · [statement](../DFVS/RamReach.lean#L151) · [proof](../DFVS/RamReach.lean#L152-L153) | §11 |
| [`RamReach.Stack.write`](../DFVS/RamReach.lean#L155-L162) (private) · [statement](../DFVS/RamReach.lean#L155-L156) · [proof](../DFVS/RamReach.lean#L157-L162) | §11 |
| [`RamReach.put`](../DFVS/RamReach.lean#L164-L165) (private) | §11 |
| [`RamReach.put_ok`](../DFVS/RamReach.lean#L167-L180) (private) · [statement](../DFVS/RamReach.lean#L167-L169) · [proof](../DFVS/RamReach.lean#L170-L180) | §11 |
| [`RamReach.back`](../DFVS/RamReach.lean#L182-L185) (private) | §11 |
| [`RamReach.offer_steps`](../DFVS/RamReach.lean#L189-L221) (private) · [statement](../DFVS/RamReach.lean#L189-L192) · [proof](../DFVS/RamReach.lean#L193-L221) | §11 |
| [`RamReach.scan_steps`](../DFVS/RamReach.lean#L223-L238) (private) · [statement](../DFVS/RamReach.lean#L223-L226) · [proof](../DFVS/RamReach.lean#L227-L238) | [ramreach L70](ramreach.tex#L70) |
| [`RamReach.seed_steps`](../DFVS/RamReach.lean#L242-L276) (private) · [statement](../DFVS/RamReach.lean#L242-L245) · [proof](../DFVS/RamReach.lean#L246-L276) | [ramreach L77](ramreach.tex#L77) |
| [`RamReach.unstack`](../DFVS/RamReach.lean#L278-L281) (private) · [statement](../DFVS/RamReach.lean#L278-L279) · [proof](../DFVS/RamReach.lean#L280-L281) | §11 |
| [`RamReach.pop_nil`](../DFVS/RamReach.lean#L283-L292) (private) · [statement](../DFVS/RamReach.lean#L283-L284) · [proof](../DFVS/RamReach.lean#L285-L292) | §11 |
| [`RamReach.visit_steps`](../DFVS/RamReach.lean#L294-L326) (private) · [statement](../DFVS/RamReach.lean#L294-L297) · [proof](../DFVS/RamReach.lean#L298-L326) | [ramreach L85](ramreach.tex#L85) |
| [`RamReach.clear_steps`](../DFVS/RamReach.lean#L330-L360) (private) · [statement](../DFVS/RamReach.lean#L330-L332) · [proof](../DFVS/RamReach.lean#L333-L360) | §11 |
| [`RamReach.initial`](../DFVS/RamReach.lean#L363-L364) | §11 |
| [`RamReach.Refines`](../DFVS/RamReach.lean#L368-L371) | §11 |
| [`RamReach.setup_steps`](../DFVS/RamReach.lean#L373-L381) (private) · [statement](../DFVS/RamReach.lean#L373-L376) · [proof](../DFVS/RamReach.lean#L377-L381) | §11 |
| [`RamReach.Represents.run`](../DFVS/RamReach.lean#L383-L394) · [statement](../DFVS/RamReach.lean#L383-L384) · [proof](../DFVS/RamReach.lean#L385-L394) | [ramreach L42](ramreach.tex#L42), [ramreach L55](ramreach.tex#L55) |
| [`RamReach.Represents.positive`](../DFVS/RamReach.lean#L396-L408) · [statement](../DFVS/RamReach.lean#L396-L397) · [proof](../DFVS/RamReach.lean#L398-L408) | [ramreach L42](ramreach.tex#L42), [ramreach L55](ramreach.tex#L55) |
| [`RamReach.table`](../DFVS/RamReach.lean#L417-L419) (private) | §11 |
| [`RamReach.Slot`](../DFVS/RamReach.lean#L421) (private) | §11 |
| [`RamReach.slots`](../DFVS/RamReach.lean#L423-L430) (private) · [statement](../DFVS/RamReach.lean#L423-L424) · [proof](../DFVS/RamReach.lean#L425-L430) | §11 |
| [`RamReach.address`](../DFVS/RamReach.lean#L432-L434) (private) | §11 |
| [`RamReach.layout`](../DFVS/RamReach.lean#L436-L442) (private) | §11 |
| [`RamReach.layout_chain`](../DFVS/RamReach.lean#L444-L459) (private) · [statement](../DFVS/RamReach.lean#L444-L446) · [proof](../DFVS/RamReach.lean#L447-L459) | [ramreach L23](ramreach.tex#L23) |
| [`RamReach.exists_input`](../DFVS/RamReach.lean#L463-L471) · [statement](../DFVS/RamReach.lean#L463-L464) · [proof](../DFVS/RamReach.lean#L465-L471) | [ramreach L19](ramreach.tex#L19), [ramreach L23](ramreach.tex#L23) |
| [`RamReach.CorrectAt`](../DFVS/RamReach.lean#L475-L478) | §11 |
| [`RamReach.Refines.correctAt`](../DFVS/RamReach.lean#L480-L493) · [statement](../DFVS/RamReach.lean#L480-L482) · [proof](../DFVS/RamReach.lean#L483-L493) | §11 |
| [`RamReach.Represents.run_linear`](../DFVS/RamReach.lean#L497-L504) · [statement](../DFVS/RamReach.lean#L497-L499) · [proof](../DFVS/RamReach.lean#L500-L504) | [ramreach L89](ramreach.tex#L89) |
| [`RamReach.Represents.positive_linear`](../DFVS/RamReach.lean#L508-L513) · [statement](../DFVS/RamReach.lean#L508-L509) · [proof](../DFVS/RamReach.lean#L510-L513) | [ramreach L90](ramreach.tex#L90) |

### [RamFilter](../DFVS/RamFilter.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFilter.masked`](../DFVS/RamFilter.lean#L25-L26) | §11 |
| [`RamFilter.masked_chain`](../DFVS/RamFilter.lean#L28-L32) (private) · [statement](../DFVS/RamFilter.lean#L28-L29) · [proof](../DFVS/RamFilter.lean#L30-L32) | §11 |
| [`RamFilter.masked_represents`](../DFVS/RamFilter.lean#L34-L36) · [statement](../DFVS/RamFilter.lean#L34-L35) · [proof](../DFVS/RamFilter.lean#L36) | §11 |
| [`RamFilter.time`](../DFVS/RamFilter.lean#L40-L41) | §11 |
| [`RamFilter.finish`](../DFVS/RamFilter.lean#L43-L44) | §11 |
| [`RamFilter.marks`](../DFVS/RamFilter.lean#L47-L48) | §11 |
| [`RamFilter.Stops.mk`](../DFVS/RamFilter.lean#L51) | §11 |
| [`RamFilter.Stops`](../DFVS/RamFilter.lean#L51-L56) | §11 |
| [`RamFilter.Stops.casesOn`](../DFVS/RamFilter.lean#L51-L56) | §11 |
| [`RamFilter.Stops.rec`](../DFVS/RamFilter.lean#L51-L56) | §11 |
| [`RamFilter.Stops.recOn`](../DFVS/RamFilter.lean#L51-L56) | §11 |
| [`RamFilter.Stops.halt`](../DFVS/RamFilter.lean#L53) | §11 |
| [`RamFilter.Stops.first`](../DFVS/RamFilter.lean#L54) | §11 |
| [`RamFilter.Stops.bound`](../DFVS/RamFilter.lean#L55) | §11 |
| [`RamFilter.Stops.result`](../DFVS/RamFilter.lean#L56) | §11 |
| [`RamFilter.stops_of_correctAt`](../DFVS/RamFilter.lean#L58-L81) · [statement](../DFVS/RamFilter.lean#L58-L59) · [proof](../DFVS/RamFilter.lean#L60-L81) | [ramreach L127](ramreach.tex#L127) |
| [`RamFilter.Rows.mk`](../DFVS/RamFilter.lean#L85) | §11 |
| [`RamFilter.Rows`](../DFVS/RamFilter.lean#L85-L90) | §11 |
| [`RamFilter.Rows.casesOn`](../DFVS/RamFilter.lean#L85-L90) | §11 |
| [`RamFilter.Rows.rec`](../DFVS/RamFilter.lean#L85-L90) | §11 |
| [`RamFilter.Rows.recOn`](../DFVS/RamFilter.lean#L85-L90) | §11 |
| [`RamFilter.Rows.positive`](../DFVS/RamFilter.lean#L87) | §11 |
| [`RamFilter.Rows.ordinary`](../DFVS/RamFilter.lean#L89) | §11 |
| [`RamFilter.indexed_filters`](../DFVS/RamFilter.lean#L94-L111) · [statement](../DFVS/RamFilter.lean#L94-L95) · [proof](../DFVS/RamFilter.lean#L96-L111) | [ramreach L116](ramreach.tex#L116) |
| [`RamFilter.exists_layout`](../DFVS/RamFilter.lean#L115-L125) · [statement](../DFVS/RamFilter.lean#L115-L117) · [proof](../DFVS/RamFilter.lean#L118-L125) | [ramreach L116](ramreach.tex#L116) |
| [`RamFilter.Scratch`](../DFVS/RamFilter.lean#L127) | §11 |
| [`RamFilter.boundaryTime`](../DFVS/RamFilter.lean#L130-L132) | [ramreach L93](ramreach.tex#L93) |
| [`RamFilter.gateTime`](../DFVS/RamFilter.lean#L135-L137) | [ramreach L93](ramreach.tex#L93) |
| [`RamFilter.Rows.times`](../DFVS/RamFilter.lean#L141-L153) · [statement](../DFVS/RamFilter.lean#L141-L143) · [proof](../DFVS/RamFilter.lean#L144-L153) | [ramreach L103](ramreach.tex#L103), [ramreach L114](ramreach.tex#L114) |
| [`RamFilter.Rows.quadratic`](../DFVS/RamFilter.lean#L156-L166) · [statement](../DFVS/RamFilter.lean#L156-L158) · [proof](../DFVS/RamFilter.lean#L159-L166) | [ramreach L129](ramreach.tex#L129) |
| [`RamFilter.Rows.measured`](../DFVS/RamFilter.lean#L170-L184) · [statement](../DFVS/RamFilter.lean#L170-L174) · [proof](../DFVS/RamFilter.lean#L175-L184) | [ramreach L103](ramreach.tex#L103), [ramreach L114](ramreach.tex#L114) |
| [`RamFilter.Rows.boundaries_eq`](../DFVS/RamFilter.lean#L188-L199) · [statement](../DFVS/RamFilter.lean#L188-L194) · [proof](../DFVS/RamFilter.lean#L195-L199) | [ramreach L121](ramreach.tex#L121) |
| [`RamFilter.Rows.gates_eq`](../DFVS/RamFilter.lean#L201-L213) · [statement](../DFVS/RamFilter.lean#L201-L207) · [proof](../DFVS/RamFilter.lean#L208-L213) | [ramreach L121](ramreach.tex#L121) |

### [RamCheck](../DFVS/RamCheck.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamCheck.Bits`](../DFVS/RamCheck.lean#L14) | §11 |
| [`RamCheck.members`](../DFVS/RamCheck.lean#L18) | §11 |
| [`RamCheck.mem_members`](../DFVS/RamCheck.lean#L20-L21) · [statement](../DFVS/RamCheck.lean#L20-L21) · [proof](../DFVS/RamCheck.lean#L21) | §11 |
| [`RamCheck.bits`](../DFVS/RamCheck.lean#L24) | §11 |
| [`RamCheck.members_bits`](../DFVS/RamCheck.lean#L26-L28) · [statement](../DFVS/RamCheck.lean#L26) · [proof](../DFVS/RamCheck.lean#L27-L28) | §11 |
| [`RamCheck.Reg.mk`](../DFVS/RamCheck.lean#L30) | §11 |
| [`RamCheck.Reg.mk.noConfusion`](../DFVS/RamCheck.lean#L30) | §11 |
| [`RamCheck.Reg`](../DFVS/RamCheck.lean#L30-L33) | §11 |
| [`RamCheck.Reg.casesOn`](../DFVS/RamCheck.lean#L30-L33) | §11 |
| [`RamCheck.Reg.noConfusion`](../DFVS/RamCheck.lean#L30-L33) | §11 |
| [`RamCheck.Reg.rec`](../DFVS/RamCheck.lean#L30-L33) | §11 |
| [`RamCheck.Reg.recOn`](../DFVS/RamCheck.lean#L30-L33) | §11 |
| [`RamCheck.Reg.count`](../DFVS/RamCheck.lean#L31) | §11 |
| [`RamCheck.Reg.ok`](../DFVS/RamCheck.lean#L32) | §11 |
| [`RamCheck.instDecidableEqReg`](../DFVS/RamCheck.lean#L33) | §11 |
| [`RamCheck.instDecidableEqReg.decEq`](../DFVS/RamCheck.lean#L33) | §11 |
| [`RamCheck.instReprReg`](../DFVS/RamCheck.lean#L33) | §11 |
| [`RamCheck.instReprReg.repr`](../DFVS/RamCheck.lean#L33) | §11 |
| [`RamCheck.start`](../DFVS/RamCheck.lean#L35) | §11 |
| [`RamCheck.step`](../DFVS/RamCheck.lean#L38-L40) | §11 |
| [`RamCheck.scan`](../DFVS/RamCheck.lean#L43-L47) | §11 |
| [`RamCheck.hits`](../DFVS/RamCheck.lean#L49-L50) (private) | §11 |
| [`RamCheck.next_hits`](../DFVS/RamCheck.lean#L52-L69) (private) · [statement](../DFVS/RamCheck.lean#L52-L53) · [proof](../DFVS/RamCheck.lean#L54-L69) | §11 |
| [`RamCheck.scan_spec`](../DFVS/RamCheck.lean#L72-L97) · [statement](../DFVS/RamCheck.lean#L72-L77) · [proof](../DFVS/RamCheck.lean#L78-L97) | [ram L104](ram.tex#L104) |
| [`RamCheck.test`](../DFVS/RamCheck.lean#L99-L101) | §11 |
| [`RamCheck.test_spec`](../DFVS/RamCheck.lean#L103-L119) · [statement](../DFVS/RamCheck.lean#L103-L106) · [proof](../DFVS/RamCheck.lean#L107-L119) | §11 |
| [`RamCheck.PC`](../DFVS/RamCheck.lean#L123-L128) | §11 |
| [`RamCheck.PC.casesOn`](../DFVS/RamCheck.lean#L123-L128) | §11 |
| [`RamCheck.PC.ctorElim`](../DFVS/RamCheck.lean#L123-L128) | §11 |
| [`RamCheck.PC.noConfusion`](../DFVS/RamCheck.lean#L123-L128) | §11 |
| [`RamCheck.PC.rec`](../DFVS/RamCheck.lean#L123-L128) | §11 |
| [`RamCheck.PC.recOn`](../DFVS/RamCheck.lean#L123-L128) | §11 |
| [`RamCheck.PC.readX`](../DFVS/RamCheck.lean#L124) | §11 |
| [`RamCheck.PC.readX.elim`](../DFVS/RamCheck.lean#L124) | §11 |
| [`RamCheck.PC.readX.noConfusion`](../DFVS/RamCheck.lean#L124) | §11 |
| [`RamCheck.PC.readU`](../DFVS/RamCheck.lean#L125) | §11 |
| [`RamCheck.PC.readU.elim`](../DFVS/RamCheck.lean#L125) | §11 |
| [`RamCheck.PC.readU.noConfusion`](../DFVS/RamCheck.lean#L125) | §11 |
| [`RamCheck.PC.readW`](../DFVS/RamCheck.lean#L126) | §11 |
| [`RamCheck.PC.readW.elim`](../DFVS/RamCheck.lean#L126) | §11 |
| [`RamCheck.PC.readW.noConfusion`](../DFVS/RamCheck.lean#L126) | §11 |
| [`RamCheck.PC.halt`](../DFVS/RamCheck.lean#L127) | §11 |
| [`RamCheck.PC.halt.elim`](../DFVS/RamCheck.lean#L127) | §11 |
| [`RamCheck.PC.halt.noConfusion`](../DFVS/RamCheck.lean#L127) | §11 |
| [`RamCheck.instDecidableEqPC`](../DFVS/RamCheck.lean#L128) | §11 |
| [`RamCheck.instDecidableEqPC.decEq`](../DFVS/RamCheck.lean#L128) | §11 |
| [`RamCheck.instReprPC`](../DFVS/RamCheck.lean#L128) | §11 |
| [`RamCheck.instReprPC.repr`](../DFVS/RamCheck.lean#L128) | §11 |
| [`RamCheck.tick`](../DFVS/RamCheck.lean#L130-L139) | §11 |
| [`RamCheck.drive`](../DFVS/RamCheck.lean#L141-L143) | §11 |
| [`RamCheck.drive_scan`](../DFVS/RamCheck.lean#L145-L152) · [statement](../DFVS/RamCheck.lean#L145-L146) · [proof](../DFVS/RamCheck.lean#L147-L152) | [ram L106](ram.tex#L106) |
| [`RamCheck.drive_test`](../DFVS/RamCheck.lean#L154-L157) · [statement](../DFVS/RamCheck.lean#L154-L155) · [proof](../DFVS/RamCheck.lean#L156-L157) | [ram L90](ram.tex#L90), [ram L98](ram.tex#L98) |
| [`RamCheck.run`](../DFVS/RamCheck.lean#L161-L164) | §11 |
| [`RamCheck.run_spec`](../DFVS/RamCheck.lean#L166-L171) · [statement](../DFVS/RamCheck.lean#L166-L168) · [proof](../DFVS/RamCheck.lean#L169-L171) | [ram L90](ram.tex#L90), [ram L98](ram.tex#L98) |

### [RamBridge](../DFVS/RamBridge.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamCycle.Input.withMask`](../DFVS/RamBridge.lean#L10-L11) | §11 |
| [`RamCycle.Input.withMask_graph`](../DFVS/RamBridge.lean#L13-L14) · [statement](../DFVS/RamBridge.lean#L13-L14) · [proof](../DFVS/RamBridge.lean#L14) | §11 |
| [`RamCycle.Input.withMask_arcs`](../DFVS/RamBridge.lean#L16-L17) · [statement](../DFVS/RamBridge.lean#L16-L17) · [proof](../DFVS/RamBridge.lean#L17) | §11 |
| [`RamCycle.Input.withMask_removed`](../DFVS/RamBridge.lean#L19-L20) · [statement](../DFVS/RamBridge.lean#L19-L20) · [proof](../DFVS/RamBridge.lean#L20) | §11 |
| [`RamCycle.Input.Simple`](../DFVS/RamBridge.lean#L24) | §11 |
| [`RamCycle.Input.arcs_eq`](../DFVS/RamBridge.lean#L26-L33) · [statement](../DFVS/RamBridge.lean#L26-L27) · [proof](../DFVS/RamBridge.lean#L28-L33) | [ram L203](ram.tex#L203) |
| [`RamCycle.rows_exist`](../DFVS/RamBridge.lean#L35-L43) · [statement](../DFVS/RamBridge.lean#L35-L36) · [proof](../DFVS/RamBridge.lean#L37-L43) | [ram L229](ram.tex#L229) |
| [`RamCycle.width`](../DFVS/RamBridge.lean#L47) | §11 |
| [`RamCycle.fits`](../DFVS/RamBridge.lean#L49-L51) · [statement](../DFVS/RamBridge.lean#L49-L50) · [proof](../DFVS/RamBridge.lean#L51) | §11 |
| [`RamCycle.final_scan`](../DFVS/RamBridge.lean#L55-L59) · [statement](../DFVS/RamBridge.lean#L55-L56) · [proof](../DFVS/RamBridge.lean#L57-L59) | §11 |
| [`RamCycle.ticket_scan`](../DFVS/RamBridge.lean#L61-L65) · [statement](../DFVS/RamBridge.lean#L61-L63) · [proof](../DFVS/RamBridge.lean#L64-L65) | §11 |

### [RamStream](../DFVS/RamStream.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamStream.Packet`](../DFVS/RamStream.lean#L15) | §11 |
| [`RamStream.check`](../DFVS/RamStream.lean#L20-L23) | §11 |
| [`RamStream.consume`](../DFVS/RamStream.lean#L27-L35) | [guide L69](guide.tex#L69), [ram L110](ram.tex#L110), [ram L130](ram.tex#L130), [ram L160](ram.tex#L160) |
| [`RamStream.encode`](../DFVS/RamStream.lean#L37) | §11 |
| [`RamStream.check_spec`](../DFVS/RamStream.lean#L39-L49) · [statement](../DFVS/RamStream.lean#L39-L42) · [proof](../DFVS/RamStream.lean#L43-L49) | [ram L137](ram.tex#L137) |
| [`RamStream.consume_spec`](../DFVS/RamStream.lean#L51-L67) · [statement](../DFVS/RamStream.lean#L51-L55) · [proof](../DFVS/RamStream.lean#L56-L67) | [ram L126](ram.tex#L126), [ram L134](ram.tex#L134) |
| [`RamStream.states`](../DFVS/RamStream.lean#L71-L74) | §11 |
| [`RamStream.volume`](../DFVS/RamStream.lean#L76-L82) · [statement](../DFVS/RamStream.lean#L76-L77) · [proof](../DFVS/RamStream.lean#L78-L82) | §11 |
| [`RamStream.measured`](../DFVS/RamStream.lean#L84-L98) · [statement](../DFVS/RamStream.lean#L84-L88) · [proof](../DFVS/RamStream.lean#L89-L98) | §11 |

### [RamMachine](../DFVS/RamMachine.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamStream.Control`](../DFVS/RamMachine.lean#L15-L24) | §11 |
| [`RamStream.Control.casesOn`](../DFVS/RamMachine.lean#L15-L24) | §11 |
| [`RamStream.Control.ctorElim`](../DFVS/RamMachine.lean#L15-L24) | §11 |
| [`RamStream.Control.noConfusion`](../DFVS/RamMachine.lean#L15-L24) | §11 |
| [`RamStream.Control.rec`](../DFVS/RamMachine.lean#L15-L24) | §11 |
| [`RamStream.Control.recOn`](../DFVS/RamMachine.lean#L15-L24) | §11 |
| [`RamStream.Control.ready`](../DFVS/RamMachine.lean#L16) | §11 |
| [`RamStream.Control.ready.elim`](../DFVS/RamMachine.lean#L16) | §11 |
| [`RamStream.Control.ready.noConfusion`](../DFVS/RamMachine.lean#L16) | §11 |
| [`RamStream.Control.testing`](../DFVS/RamMachine.lean#L17) | §11 |
| [`RamStream.Control.testing.elim`](../DFVS/RamMachine.lean#L17) | §11 |
| [`RamStream.Control.testing.noConfusion`](../DFVS/RamMachine.lean#L17) | §11 |
| [`RamStream.Control.erase`](../DFVS/RamMachine.lean#L18) | §11 |
| [`RamStream.Control.erase.elim`](../DFVS/RamMachine.lean#L18) | §11 |
| [`RamStream.Control.erase.noConfusion`](../DFVS/RamMachine.lean#L18) | §11 |
| [`RamStream.Control.grey`](../DFVS/RamMachine.lean#L19) | §11 |
| [`RamStream.Control.grey.elim`](../DFVS/RamMachine.lean#L19) | §11 |
| [`RamStream.Control.grey.noConfusion`](../DFVS/RamMachine.lean#L19) | §11 |
| [`RamStream.Control.black`](../DFVS/RamMachine.lean#L20) | §11 |
| [`RamStream.Control.black.elim`](../DFVS/RamMachine.lean#L20) | §11 |
| [`RamStream.Control.black.noConfusion`](../DFVS/RamMachine.lean#L20) | §11 |
| [`RamStream.Control.cursor`](../DFVS/RamMachine.lean#L21) | §11 |
| [`RamStream.Control.cursor.elim`](../DFVS/RamMachine.lean#L21) | §11 |
| [`RamStream.Control.cursor.noConfusion`](../DFVS/RamMachine.lean#L21) | §11 |
| [`RamStream.Control.dfs`](../DFVS/RamMachine.lean#L22) | §11 |
| [`RamStream.Control.dfs.elim`](../DFVS/RamMachine.lean#L22) | §11 |
| [`RamStream.Control.dfs.noConfusion`](../DFVS/RamMachine.lean#L22) | §11 |
| [`RamStream.Control.reply`](../DFVS/RamMachine.lean#L23) | §11 |
| [`RamStream.Control.reply.elim`](../DFVS/RamMachine.lean#L23) | §11 |
| [`RamStream.Control.reply.noConfusion`](../DFVS/RamMachine.lean#L23) | §11 |
| [`RamStream.Control.halt`](../DFVS/RamMachine.lean#L24) | §11 |
| [`RamStream.Control.halt.elim`](../DFVS/RamMachine.lean#L24) | §11 |
| [`RamStream.Control.halt.noConfusion`](../DFVS/RamMachine.lean#L24) | §11 |
| [`RamStream.Config`](../DFVS/RamMachine.lean#L28) | §11 |
| [`RamStream.next`](../DFVS/RamMachine.lean#L30-L51) | [ram L110](ram.tex#L110), [ram L165](ram.tex#L165) |
| [`RamStream.masks`](../DFVS/RamMachine.lean#L55-L64) (private) · [statement](../DFVS/RamMachine.lean#L55-L57) · [proof](../DFVS/RamMachine.lean#L58-L64) | §11 |
| [`RamStream.eraseSteps`](../DFVS/RamMachine.lean#L66-L79) (private) · [statement](../DFVS/RamMachine.lean#L66-L68) · [proof](../DFVS/RamMachine.lean#L69-L79) | §11 |
| [`RamStream.dfsSteps`](../DFVS/RamMachine.lean#L81-L88) (private) · [statement](../DFVS/RamMachine.lean#L81-L83) · [proof](../DFVS/RamMachine.lean#L84-L88) | §11 |
| [`RamStream.beforeDFS`](../DFVS/RamMachine.lean#L90-L101) (private) · [statement](../DFVS/RamMachine.lean#L90-L92) · [proof](../DFVS/RamMachine.lean#L93-L101) | §11 |
| [`RamStream.beforeReply`](../DFVS/RamMachine.lean#L103-L117) (private) · [statement](../DFVS/RamMachine.lean#L103-L105) · [proof](../DFVS/RamMachine.lean#L106-L117) | §11 |
| [`RamStream.packet_trace`](../DFVS/RamMachine.lean#L119-L125) · [statement](../DFVS/RamMachine.lean#L119-L122) · [proof](../DFVS/RamMachine.lean#L123-L125) | [ram L141](ram.tex#L141) |
| [`RamStream.trace`](../DFVS/RamMachine.lean#L129-L142) · [statement](../DFVS/RamMachine.lean#L129-L131) · [proof](../DFVS/RamMachine.lean#L132-L142) | [ram L126](ram.tex#L126), [ram L134](ram.tex#L134) |
| [`RamStream.Halted`](../DFVS/RamMachine.lean#L144) | §11 |
| [`RamStream.fixed`](../DFVS/RamMachine.lean#L146-L151) (private) · [statement](../DFVS/RamMachine.lean#L146) · [proof](../DFVS/RamMachine.lean#L147-L151) | §11 |
| [`RamStream.lastStep`](../DFVS/RamMachine.lean#L155-L172) (private) · [statement](../DFVS/RamMachine.lean#L155-L157) · [proof](../DFVS/RamMachine.lean#L158-L172) | §11 |
| [`RamStream.halted_iff`](../DFVS/RamMachine.lean#L176-L190) · [statement](../DFVS/RamMachine.lean#L176-L177) · [proof](../DFVS/RamMachine.lean#L178-L190) | [ram L126](ram.tex#L126), [ram L134](ram.tex#L134) |
| [`RamStream.output`](../DFVS/RamMachine.lean#L193-L195) | §11 |
| [`RamStream.output_iff`](../DFVS/RamMachine.lean#L197-L199) (private) · [statement](../DFVS/RamMachine.lean#L197) · [proof](../DFVS/RamMachine.lean#L198-L199) | §11 |
| [`RamStream.instDecidableHalted`](../DFVS/RamMachine.lean#L201-L202) (private) | §11 |
| [`RamStream.Stops`](../DFVS/RamMachine.lean#L204) | §11 |
| [`RamStream.smaller`](../DFVS/RamMachine.lean#L206-L215) (private) · [statement](../DFVS/RamMachine.lean#L206-L207) · [proof](../DFVS/RamMachine.lean#L208-L215) | §11 |
| [`RamStream.tailStops`](../DFVS/RamMachine.lean#L217-L220) (private) · [statement](../DFVS/RamMachine.lean#L217-L218) · [proof](../DFVS/RamMachine.lean#L219-L220) | §11 |
| [`RamStream.loop`](../DFVS/RamMachine.lean#L224-L232) | §11 |
| [`RamStream.loop_at`](../DFVS/RamMachine.lean#L234-L251) (private) · [statement](../DFVS/RamMachine.lean#L234-L237) · [proof](../DFVS/RamMachine.lean#L238-L251) | §11 |
| [`RamStream.machine`](../DFVS/RamMachine.lean#L253-L255) | [guide L71](guide.tex#L71), [ram L159](ram.tex#L159), [ram L196](ram.tex#L196) |
| [`RamStream.machine_eq`](../DFVS/RamMachine.lean#L257-L261) · [statement](../DFVS/RamMachine.lean#L257-L258) · [proof](../DFVS/RamMachine.lean#L259-L261) | [ram L158](ram.tex#L158), [ram L164](ram.tex#L164) |

### [RamLabel](../DFVS/RamLabel.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamLabel.graph`](../DFVS/RamLabel.lean#L14) | §11 |
| [`RamLabel.label`](../DFVS/RamLabel.lean#L16-L17) | §11 |
| [`RamLabel.unlabel`](../DFVS/RamLabel.lean#L19-L22) · [statement](../DFVS/RamLabel.lean#L19-L20) · [proof](../DFVS/RamLabel.lean#L21-L22) | §11 |
| [`RamLabel.carry`](../DFVS/RamLabel.lean#L24-L30) (private) · [statement](../DFVS/RamLabel.lean#L24-L27) · [proof](../DFVS/RamLabel.lean#L28-L30) | §11 |
| [`RamLabel.fvs`](../DFVS/RamLabel.lean#L32-L41) · [statement](../DFVS/RamLabel.lean#L32-L33) · [proof](../DFVS/RamLabel.lean#L34-L41) | [ram L194](ram.tex#L194) |
| [`RamLabel.arcs`](../DFVS/RamLabel.lean#L46-L58) · [statement](../DFVS/RamLabel.lean#L46) · [proof](../DFVS/RamLabel.lean#L47-L58) | [ram L203](ram.tex#L203) |
| [`RamLabel.relabel_accept`](../DFVS/RamLabel.lean#L61-L63) · [statement](../DFVS/RamLabel.lean#L61-L62) · [proof](../DFVS/RamLabel.lean#L63) | [ram L195](ram.tex#L195) |
| [`RamLabel.verify`](../DFVS/RamLabel.lean#L68-L71) | [ram L196](ram.tex#L196) |
| [`RamLabel.verify_spec`](../DFVS/RamLabel.lean#L73-L86) · [statement](../DFVS/RamLabel.lean#L73-L77) · [proof](../DFVS/RamLabel.lean#L78-L86) | [ram L183](ram.tex#L183), [ram L190](ram.tex#L190) |
| [`RamLabel.records`](../DFVS/RamLabel.lean#L88-L90) | §11 |
| [`RamLabel.records_pos`](../DFVS/RamLabel.lean#L94-L105) · [statement](../DFVS/RamLabel.lean#L94-L95) · [proof](../DFVS/RamLabel.lean#L96-L105) | [ram L208](ram.tex#L208) |
| [`RamLabel.volume`](../DFVS/RamLabel.lean#L107-L117) · [statement](../DFVS/RamLabel.lean#L107-L109) · [proof](../DFVS/RamLabel.lean#L110-L117) | [ram L204](ram.tex#L204) |
| [`RamLabel.indexed`](../DFVS/RamLabel.lean#L120-L124) | §11 |
| [`RamLabel.indexed_spec`](../DFVS/RamLabel.lean#L126-L153) · [statement](../DFVS/RamLabel.lean#L126-L129) · [proof](../DFVS/RamLabel.lean#L130-L153) | [ram L183](ram.tex#L183), [ram L190](ram.tex#L190) |

### [RamLift](../DFVS/RamLift.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamLift.Call`](../DFVS/RamLift.lean#L21-L22) | §11 |
| [`RamLift.Good`](../DFVS/RamLift.lean#L24-L28) | §11 |
| [`RamLift.Matches`](../DFVS/RamLift.lean#L32-L33) (private) | §11 |
| [`RamLift.scaled_add`](../DFVS/RamLift.lean#L35-L38) (private) · [statement](../DFVS/RamLift.lean#L35-L36) · [proof](../DFVS/RamLift.lean#L37-L38) | §11 |
| [`RamLift.unchanged`](../DFVS/RamLift.lean#L40) (private) · [statement](../DFVS/RamLift.lean#L40) · [proof](../DFVS/RamLift.lean#L40) | §11 |
| [`RamLift.trial`](../DFVS/RamLift.lean#L43-L51) (private) | §11 |
| [`RamLift.trial_matches`](../DFVS/RamLift.lean#L53-L66) (private) · [statement](../DFVS/RamLift.lean#L53-L55) · [proof](../DFVS/RamLift.lean#L56-L66) | §11 |
| [`RamLift.guess`](../DFVS/RamLift.lean#L73-L80) | §11 |
| [`RamLift.guess_matches`](../DFVS/RamLift.lean#L82-L92) (private) · [statement](../DFVS/RamLift.lean#L82-L84) · [proof](../DFVS/RamLift.lean#L85-L92) | §11 |
| [`RamLift.compress_eq_trial`](../DFVS/RamLift.lean#L94-L102) (private) · [statement](../DFVS/RamLift.lean#L94-L95) · [proof](../DFVS/RamLift.lean#L96-L102) | §11 |
| [`RamLift.tryGuesses`](../DFVS/RamLift.lean#L104-L105) | §11 |
| [`RamLift.guesses_match`](../DFVS/RamLift.lean#L107-L111) (private) · [statement](../DFVS/RamLift.lean#L107-L109) · [proof](../DFVS/RamLift.lean#L110-L111) | §11 |
| [`RamLift.restoreVertex`](../DFVS/RamLift.lean#L113-L118) | §11 |
| [`RamLift.restore_matches`](../DFVS/RamLift.lean#L120-L127) (private) · [statement](../DFVS/RamLift.lean#L120-L122) · [proof](../DFVS/RamLift.lean#L123-L127) | §11 |
| [`RamLift.insertVertices`](../DFVS/RamLift.lean#L129-L137) | §11 |
| [`RamLift.insert_matches`](../DFVS/RamLift.lean#L139-L153) (private) · [statement](../DFVS/RamLift.lean#L139-L141) · [proof](../DFVS/RamLift.lean#L142-L153) | §11 |
| [`RamLift.budgets`](../DFVS/RamLift.lean#L155-L165) | §11 |
| [`RamLift.budgets_match`](../DFVS/RamLift.lean#L167-L182) (private) · [statement](../DFVS/RamLift.lean#L167-L169) · [proof](../DFVS/RamLift.lean#L170-L182) | §11 |
| [`RamLift.knownSet`](../DFVS/RamLift.lean#L188-L192) | §11 |
| [`RamLift.knownSet_spec`](../DFVS/RamLift.lean#L194-L202) · [statement](../DFVS/RamLift.lean#L194-L197) · [proof](../DFVS/RamLift.lean#L198-L202) | §11 |
| [`RamLift.join`](../DFVS/RamLift.lean#L207-L211) | §11 |
| [`RamLift.join_matches`](../DFVS/RamLift.lean#L213-L224) (private) · [statement](../DFVS/RamLift.lean#L213-L216) · [proof](../DFVS/RamLift.lean#L217-L224) | §11 |
| [`RamLift.search`](../DFVS/RamLift.lean#L228-L239) | §11 |
| [`RamLift.search_matches`](../DFVS/RamLift.lean#L241-L257) (private) · [statement](../DFVS/RamLift.lean#L241-L243) · [proof](../DFVS/RamLift.lean#L244-L257) | §11 |
| [`RamLift.solve`](../DFVS/RamLift.lean#L259-L261) | §11 |
| [`RamLift.solve_spec`](../DFVS/RamLift.lean#L265-L270) · [statement](../DFVS/RamLift.lean#L265-L268) · [proof](../DFVS/RamLift.lean#L269-L270) | [ram L245](ram.tex#L245) |

### [RamMain](../DFVS/RamMain.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Ram.call`](../DFVS/RamMain.lean#L23-L26) | §11 |
| [`Ram.call_good`](../DFVS/RamMain.lean#L28-L32) · [statement](../DFVS/RamMain.lean#L28) · [proof](../DFVS/RamMain.lean#L29-L32) | [ram L231](ram.tex#L231) |
| [`Ram.hybrid`](../DFVS/RamMain.lean#L34) | [ram L219](ram.tex#L219) |
| [`Ram.hybrid_eq`](../DFVS/RamMain.lean#L36-L38) · [statement](../DFVS/RamMain.lean#L36-L37) · [proof](../DFVS/RamMain.lean#L38) | [ram L218](ram.tex#L218), [ram L228](ram.tex#L228) |
| [`Ram.hybrid_spec`](../DFVS/RamMain.lean#L40-L54) · [statement](../DFVS/RamMain.lean#L40-L42) · [proof](../DFVS/RamMain.lean#L43-L54) | [ram L218](ram.tex#L218), [ram L228](ram.tex#L228) |
| [`Ram.scan_le`](../DFVS/RamMain.lean#L57-L76) · [statement](../DFVS/RamMain.lean#L57-L58) · [proof](../DFVS/RamMain.lean#L59-L76) | [ram L274](ram.tex#L274) |
| [`Ram.Decision`](../DFVS/RamMain.lean#L82-L86) | §11 |
| [`Ram.Decision.casesOn`](../DFVS/RamMain.lean#L82-L86) | §11 |
| [`Ram.Decision.ctorElim`](../DFVS/RamMain.lean#L82-L86) | §11 |
| [`Ram.Decision.noConfusion`](../DFVS/RamMain.lean#L82-L86) | §11 |
| [`Ram.Decision.rec`](../DFVS/RamMain.lean#L82-L86) | §11 |
| [`Ram.Decision.recOn`](../DFVS/RamMain.lean#L82-L86) | §11 |
| [`Ram.Decision.emptySet`](../DFVS/RamMain.lean#L83) | §11 |
| [`Ram.Decision.emptySet.elim`](../DFVS/RamMain.lean#L83) | §11 |
| [`Ram.Decision.infeasible`](../DFVS/RamMain.lean#L84) | §11 |
| [`Ram.Decision.infeasible.elim`](../DFVS/RamMain.lean#L84) | §11 |
| [`Ram.Decision.cycle`](../DFVS/RamMain.lean#L85) | §11 |
| [`Ram.Decision.cycle.elim`](../DFVS/RamMain.lean#L85) | §11 |
| [`Ram.Decision.cycle.noConfusion`](../DFVS/RamMain.lean#L85) | §11 |
| [`Ram.instDecidableEqDecision`](../DFVS/RamMain.lean#L86) | §11 |
| [`Ram.instDecidableEqDecision.decEq`](../DFVS/RamMain.lean#L86) | §11 |
| [`Ram.instReprDecision`](../DFVS/RamMain.lean#L86) | §11 |
| [`Ram.instReprDecision.repr`](../DFVS/RamMain.lean#L86) | §11 |
| [`Ram.entry`](../DFVS/RamMain.lean#L90-L95) | [ram L252](ram.tex#L252) |
| [`Ram.entry_spec`](../DFVS/RamMain.lean#L97-L127) · [statement](../DFVS/RamMain.lean#L97-L103) · [proof](../DFVS/RamMain.lean#L104-L127) | [ram L251](ram.tex#L251), [ram L260](ram.tex#L260) |
| [`Ram.entry_cost`](../DFVS/RamMain.lean#L131-L136) · [statement](../DFVS/RamMain.lean#L131-L132) · [proof](../DFVS/RamMain.lean#L133-L136) | [ram L274](ram.tex#L274) |
| [`Ram.Decision.decode`](../DFVS/RamMain.lean#L138-L141) | §11 |
| [`Ram.base`](../DFVS/RamMain.lean#L145-L154) · [statement](../DFVS/RamMain.lean#L145-L147) · [proof](../DFVS/RamMain.lean#L148-L154) | [ram L251](ram.tex#L251), [ram L260](ram.tex#L260) |
| [`Ram.clocks_fit`](../DFVS/RamMain.lean#L158-L162) · [statement](../DFVS/RamMain.lean#L158-L160) · [proof](../DFVS/RamMain.lean#L161-L162) | [ram L122](ram.tex#L122) |
| [`Ram.Phase`](../DFVS/RamMain.lean#L166-L170) | §11 |
| [`Ram.Phase.casesOn`](../DFVS/RamMain.lean#L166-L170) | §11 |
| [`Ram.Phase.ctorElim`](../DFVS/RamMain.lean#L166-L170) | §11 |
| [`Ram.Phase.noConfusion`](../DFVS/RamMain.lean#L166-L170) | §11 |
| [`Ram.Phase.rec`](../DFVS/RamMain.lean#L166-L170) | §11 |
| [`Ram.Phase.recOn`](../DFVS/RamMain.lean#L166-L170) | §11 |
| [`Ram.Phase.cold`](../DFVS/RamMain.lean#L167) | §11 |
| [`Ram.Phase.cold.elim`](../DFVS/RamMain.lean#L167) | §11 |
| [`Ram.Phase.cold.noConfusion`](../DFVS/RamMain.lean#L167) | §11 |
| [`Ram.Phase.active`](../DFVS/RamMain.lean#L168) | §11 |
| [`Ram.Phase.active.elim`](../DFVS/RamMain.lean#L168) | §11 |
| [`Ram.Phase.active.noConfusion`](../DFVS/RamMain.lean#L168) | §11 |
| [`Ram.Phase.reply`](../DFVS/RamMain.lean#L169) | §11 |
| [`Ram.Phase.reply.elim`](../DFVS/RamMain.lean#L169) | §11 |
| [`Ram.Phase.reply.noConfusion`](../DFVS/RamMain.lean#L169) | §11 |
| [`Ram.Phase.done`](../DFVS/RamMain.lean#L170) | §11 |
| [`Ram.Phase.done.elim`](../DFVS/RamMain.lean#L170) | §11 |
| [`Ram.Phase.done.noConfusion`](../DFVS/RamMain.lean#L170) | §11 |
| [`Ram.entryStep`](../DFVS/RamMain.lean#L172-L182) | [ram L253](ram.tex#L253) |
| [`Ram.entryClear`](../DFVS/RamMain.lean#L186-L195) (private) · [statement](../DFVS/RamMain.lean#L186-L187) · [proof](../DFVS/RamMain.lean#L188-L195) | §11 |
| [`Ram.entryDFS`](../DFVS/RamMain.lean#L197-L208) (private) · [statement](../DFVS/RamMain.lean#L197-L200) · [proof](../DFVS/RamMain.lean#L201-L208) | §11 |
| [`Ram.entry_trace`](../DFVS/RamMain.lean#L212-L237) · [statement](../DFVS/RamMain.lean#L212-L215) · [proof](../DFVS/RamMain.lean#L216-L237) | [ram L251](ram.tex#L251), [ram L260](ram.tex#L260) |

## [12. Programs on indexed graphs](indexed.tex)

### [RamProgram](../DFVS/RamProgram.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Code`](../DFVS/RamProgram.lean#L17-L20) | [indexed L15](indexed.tex#L15) |
| [`Indexed.Code.below`](../DFVS/RamProgram.lean#L17-L20) | §12 |
| [`Indexed.Code.brecOn`](../DFVS/RamProgram.lean#L17-L20) | §12 |
| [`Indexed.Code.casesOn`](../DFVS/RamProgram.lean#L17-L20) | §12 |
| [`Indexed.Code.ctorElim`](../DFVS/RamProgram.lean#L17-L20) | §12 |
| [`Indexed.Code.noConfusion`](../DFVS/RamProgram.lean#L17-L20) | §12 |
| [`Indexed.Code.rec`](../DFVS/RamProgram.lean#L17-L20) | §12 |
| [`Indexed.Code.recOn`](../DFVS/RamProgram.lean#L17-L20) | §12 |
| [`Indexed.Code.ret`](../DFVS/RamProgram.lean#L18) | §12 |
| [`Indexed.Code.ret.elim`](../DFVS/RamProgram.lean#L18) | §12 |
| [`Indexed.Code.ret.noConfusion`](../DFVS/RamProgram.lean#L18) | §12 |
| [`Indexed.Code.step`](../DFVS/RamProgram.lean#L19) | §12 |
| [`Indexed.Code.step.elim`](../DFVS/RamProgram.lean#L19) | §12 |
| [`Indexed.Code.step.noConfusion`](../DFVS/RamProgram.lean#L19) | §12 |
| [`Indexed.Code.call`](../DFVS/RamProgram.lean#L20) | §12 |
| [`Indexed.Code.call.elim`](../DFVS/RamProgram.lean#L20) | §12 |
| [`Indexed.Code.call.noConfusion`](../DFVS/RamProgram.lean#L20) | §12 |
| [`Indexed.Code.instPure`](../DFVS/RamProgram.lean#L25) | §12 |
| [`Indexed.Code.instBind`](../DFVS/RamProgram.lean#L26) | §12 |
| [`Indexed.Code.eval`](../DFVS/RamProgram.lean#L28-L36) | [indexed L37](indexed.tex#L37) |
| [`Indexed.Code.val`](../DFVS/RamProgram.lean#L38) | §12 |
| [`Indexed.Code.time`](../DFVS/RamProgram.lean#L39) | §12 |
| [`Indexed.Code.val_ret`](../DFVS/RamProgram.lean#L41) · [statement](../DFVS/RamProgram.lean#L41) · [proof](../DFVS/RamProgram.lean#L41) | §12 |
| [`Indexed.Code.val_pure`](../DFVS/RamProgram.lean#L42) · [statement](../DFVS/RamProgram.lean#L42) · [proof](../DFVS/RamProgram.lean#L42) | §12 |
| [`Indexed.Code.time_ret`](../DFVS/RamProgram.lean#L43) · [statement](../DFVS/RamProgram.lean#L43) · [proof](../DFVS/RamProgram.lean#L43) | §12 |
| [`Indexed.Code.time_pure`](../DFVS/RamProgram.lean#L44) · [statement](../DFVS/RamProgram.lean#L44) · [proof](../DFVS/RamProgram.lean#L44) | §12 |
| [`Indexed.Code.val_step`](../DFVS/RamProgram.lean#L45) · [statement](../DFVS/RamProgram.lean#L45) · [proof](../DFVS/RamProgram.lean#L45) | §12 |
| [`Indexed.Code.time_step`](../DFVS/RamProgram.lean#L46) · [statement](../DFVS/RamProgram.lean#L46) · [proof](../DFVS/RamProgram.lean#L46) | §12 |
| [`Indexed.Code.val_bind`](../DFVS/RamProgram.lean#L47-L48) · [statement](../DFVS/RamProgram.lean#L47-L48) · [proof](../DFVS/RamProgram.lean#L48) | §12 |
| [`Indexed.Code.time_bind`](../DFVS/RamProgram.lean#L49-L50) · [statement](../DFVS/RamProgram.lean#L49-L50) · [proof](../DFVS/RamProgram.lean#L50) | §12 |
| [`Indexed.Code.Stack`](../DFVS/RamProgram.lean#L52-L54) | §12 |
| [`Indexed.Code.Stack.below`](../DFVS/RamProgram.lean#L52-L54) | §12 |
| [`Indexed.Code.Stack.brecOn`](../DFVS/RamProgram.lean#L52-L54) | §12 |
| [`Indexed.Code.Stack.casesOn`](../DFVS/RamProgram.lean#L52-L54) | §12 |
| [`Indexed.Code.Stack.ctorElim`](../DFVS/RamProgram.lean#L52-L54) | §12 |
| [`Indexed.Code.Stack.noConfusion`](../DFVS/RamProgram.lean#L52-L54) | §12 |
| [`Indexed.Code.Stack.rec`](../DFVS/RamProgram.lean#L52-L54) | §12 |
| [`Indexed.Code.Stack.recOn`](../DFVS/RamProgram.lean#L52-L54) | §12 |
| [`Indexed.Code.Stack.nil`](../DFVS/RamProgram.lean#L53) | §12 |
| [`Indexed.Code.Stack.nil.elim`](../DFVS/RamProgram.lean#L53) | §12 |
| [`Indexed.Code.Stack.push`](../DFVS/RamProgram.lean#L54) | §12 |
| [`Indexed.Code.Stack.push.elim`](../DFVS/RamProgram.lean#L54) | §12 |
| [`Indexed.Code.Stack.push.noConfusion`](../DFVS/RamProgram.lean#L54) | §12 |
| [`Indexed.Code.Config`](../DFVS/RamProgram.lean#L56-L58) | §12 |
| [`Indexed.Code.Config.casesOn`](../DFVS/RamProgram.lean#L56-L58) | §12 |
| [`Indexed.Code.Config.ctorElim`](../DFVS/RamProgram.lean#L56-L58) | §12 |
| [`Indexed.Code.Config.noConfusion`](../DFVS/RamProgram.lean#L56-L58) | §12 |
| [`Indexed.Code.Config.rec`](../DFVS/RamProgram.lean#L56-L58) | §12 |
| [`Indexed.Code.Config.recOn`](../DFVS/RamProgram.lean#L56-L58) | §12 |
| [`Indexed.Code.Config.run`](../DFVS/RamProgram.lean#L57) | §12 |
| [`Indexed.Code.Config.run.elim`](../DFVS/RamProgram.lean#L57) | §12 |
| [`Indexed.Code.Config.run.noConfusion`](../DFVS/RamProgram.lean#L57) | §12 |
| [`Indexed.Code.Config.done`](../DFVS/RamProgram.lean#L58) | §12 |
| [`Indexed.Code.Config.done.elim`](../DFVS/RamProgram.lean#L58) | §12 |
| [`Indexed.Code.Config.done.noConfusion`](../DFVS/RamProgram.lean#L58) | §12 |
| [`Indexed.Code.next`](../DFVS/RamProgram.lean#L60-L65) | [indexed L15](indexed.tex#L15) |
| [`Indexed.Code.resume`](../DFVS/RamProgram.lean#L67-L70) | §12 |
| [`Indexed.Code.running`](../DFVS/RamProgram.lean#L74-L106) · [statement](../DFVS/RamProgram.lean#L74-L76) · [proof](../DFVS/RamProgram.lean#L77-L106) | [indexed L35](indexed.tex#L35), [indexed L42](indexed.tex#L42) |
| [`Indexed.Code.first`](../DFVS/RamProgram.lean#L108-L111) · [statement](../DFVS/RamProgram.lean#L108-L110) · [proof](../DFVS/RamProgram.lean#L111) | [indexed L35](indexed.tex#L35), [indexed L42](indexed.tex#L42), [indexedsearch L328](indexedsearch.tex#L328) |
| [`Indexed.Code.clock`](../DFVS/RamProgram.lean#L114-L116) | [indexed L65](indexed.tex#L65) |
| [`Indexed.Code.val_clock`](../DFVS/RamProgram.lean#L118-L121) · [statement](../DFVS/RamProgram.lean#L118) · [proof](../DFVS/RamProgram.lean#L119-L121) | §12 |
| [`Indexed.Code.time_clock`](../DFVS/RamProgram.lean#L123-L126) · [statement](../DFVS/RamProgram.lean#L123) · [proof](../DFVS/RamProgram.lean#L124-L126) | §12 |
| [`Indexed.Code.scan`](../DFVS/RamProgram.lean#L129-L131) | [indexed L65](indexed.tex#L65) |
| [`Indexed.Code.val_scan`](../DFVS/RamProgram.lean#L133-L137) · [statement](../DFVS/RamProgram.lean#L133-L134) · [proof](../DFVS/RamProgram.lean#L135-L137) | [indexed L72](indexed.tex#L72) |
| [`Indexed.Code.time_scan`](../DFVS/RamProgram.lean#L139-L143) · [statement](../DFVS/RamProgram.lean#L139-L140) · [proof](../DFVS/RamProgram.lean#L141-L143) | §12 |
| [`Indexed.Code.back`](../DFVS/RamProgram.lean#L146-L150) | [indexed L65](indexed.tex#L65) |
| [`Indexed.Code.val_back`](../DFVS/RamProgram.lean#L152-L154) · [statement](../DFVS/RamProgram.lean#L152-L153) · [proof](../DFVS/RamProgram.lean#L154) | [indexed L72](indexed.tex#L72) |
| [`Indexed.Code.time_back`](../DFVS/RamProgram.lean#L156-L158) · [statement](../DFVS/RamProgram.lean#L156-L157) · [proof](../DFVS/RamProgram.lean#L158) | §12 |
| [`Indexed.Code.map`](../DFVS/RamProgram.lean#L161) | §12 |
| [`Indexed.Code.keep`](../DFVS/RamProgram.lean#L162) | §12 |
| [`Indexed.Code.keepMap`](../DFVS/RamProgram.lean#L163-L164) | §12 |
| [`Indexed.Code.val_map`](../DFVS/RamProgram.lean#L166-L168) · [statement](../DFVS/RamProgram.lean#L166) · [proof](../DFVS/RamProgram.lean#L167-L168) | §12 |
| [`Indexed.Code.val_keep`](../DFVS/RamProgram.lean#L170-L172) · [statement](../DFVS/RamProgram.lean#L170) · [proof](../DFVS/RamProgram.lean#L171-L172) | §12 |
| [`Indexed.Code.val_keepMap`](../DFVS/RamProgram.lean#L174-L177) · [statement](../DFVS/RamProgram.lean#L174-L175) · [proof](../DFVS/RamProgram.lean#L176-L177) | §12 |
| [`Indexed.Code.time_map`](../DFVS/RamProgram.lean#L179-L180) · [statement](../DFVS/RamProgram.lean#L179) · [proof](../DFVS/RamProgram.lean#L180) | §12 |
| [`Indexed.Code.time_keep`](../DFVS/RamProgram.lean#L181-L182) · [statement](../DFVS/RamProgram.lean#L181) · [proof](../DFVS/RamProgram.lean#L182) | §12 |
| [`Indexed.Code.time_keepMap`](../DFVS/RamProgram.lean#L183-L184) · [statement](../DFVS/RamProgram.lean#L183-L184) · [proof](../DFVS/RamProgram.lean#L184) | §12 |
| [`Indexed.Code.size`](../DFVS/RamProgram.lean#L186) | §12 |
| [`Indexed.Code.val_size`](../DFVS/RamProgram.lean#L188-L190) · [statement](../DFVS/RamProgram.lean#L188) · [proof](../DFVS/RamProgram.lean#L189-L190) | §12 |
| [`Indexed.Code.time_size`](../DFVS/RamProgram.lean#L191-L192) · [statement](../DFVS/RamProgram.lean#L191) · [proof](../DFVS/RamProgram.lean#L192) | [netmedian L59](netmedian.tex#L59) |

### [RamData](../DFVS/RamData.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Mask`](../DFVS/RamData.lean#L16) | [indexed L104](indexed.tex#L104) |
| [`Indexed.read`](../DFVS/RamData.lean#L18) | [indexed L104](indexed.tex#L104) |
| [`Indexed.mem_read`](../DFVS/RamData.lean#L20-L21) · [statement](../DFVS/RamData.lean#L20) · [proof](../DFVS/RamData.lean#L21) | §12 |
| [`Indexed.bits`](../DFVS/RamData.lean#L23) | [indexed L107](indexed.tex#L107) |
| [`Indexed.read_bits`](../DFVS/RamData.lean#L25-L26) · [statement](../DFVS/RamData.lean#L25-L26) · [proof](../DFVS/RamData.lean#L26) | §12 |
| [`Indexed.bits_read`](../DFVS/RamData.lean#L27-L28) · [statement](../DFVS/RamData.lean#L27-L28) · [proof](../DFVS/RamData.lean#L28) | §12 |
| [`Indexed.zero`](../DFVS/RamData.lean#L30) | §12 |
| [`Indexed.one`](../DFVS/RamData.lean#L31) | §12 |
| [`Indexed.single`](../DFVS/RamData.lean#L32) | §12 |
| [`Indexed.cup`](../DFVS/RamData.lean#L33) | §12 |
| [`Indexed.capM`](../DFVS/RamData.lean#L34) | §12 |
| [`Indexed.diff`](../DFVS/RamData.lean#L35) | §12 |
| [`Indexed.read_zero`](../DFVS/RamData.lean#L41) · [statement](../DFVS/RamData.lean#L41) · [proof](../DFVS/RamData.lean#L41) | §12 |
| [`Indexed.read_one`](../DFVS/RamData.lean#L43) · [statement](../DFVS/RamData.lean#L43) · [proof](../DFVS/RamData.lean#L43) | §12 |
| [`Indexed.read_single`](../DFVS/RamData.lean#L44) · [statement](../DFVS/RamData.lean#L44) · [proof](../DFVS/RamData.lean#L44) | §12 |
| [`Indexed.read_cup`](../DFVS/RamData.lean#L45) · [statement](../DFVS/RamData.lean#L45) · [proof](../DFVS/RamData.lean#L45) | §12 |
| [`Indexed.read_capM`](../DFVS/RamData.lean#L46) · [statement](../DFVS/RamData.lean#L46) · [proof](../DFVS/RamData.lean#L46) | §12 |
| [`Indexed.read_diff`](../DFVS/RamData.lean#L47) · [statement](../DFVS/RamData.lean#L47) · [proof](../DFVS/RamData.lean#L47) | §12 |
| [`Indexed.Data.mk`](../DFVS/RamData.lean#L51) | §12 |
| [`Indexed.Data.mk.noConfusion`](../DFVS/RamData.lean#L51) | §12 |
| [`Indexed.Data`](../DFVS/RamData.lean#L51-L53) | [indexed L77](indexed.tex#L77) |
| [`Indexed.Data.casesOn`](../DFVS/RamData.lean#L51-L53) | §12 |
| [`Indexed.Data.noConfusion`](../DFVS/RamData.lean#L51-L53) | §12 |
| [`Indexed.Data.rec`](../DFVS/RamData.lean#L51-L53) | §12 |
| [`Indexed.Data.recOn`](../DFVS/RamData.lean#L51-L53) | §12 |
| [`Indexed.Data.vs`](../DFVS/RamData.lean#L52) | §12 |
| [`Indexed.Data.es`](../DFVS/RamData.lean#L53) | §12 |
| [`Indexed.Data.Valid.mk`](../DFVS/RamData.lean#L58) | §12 |
| [`Indexed.Data.Valid`](../DFVS/RamData.lean#L58-L60) | [indexed L77](indexed.tex#L77) |
| [`Indexed.Data.Valid.casesOn`](../DFVS/RamData.lean#L58-L60) | §12 |
| [`Indexed.Data.Valid.rec`](../DFVS/RamData.lean#L58-L60) | §12 |
| [`Indexed.Data.Valid.recOn`](../DFVS/RamData.lean#L58-L60) | §12 |
| [`Indexed.Data.Valid.verts`](../DFVS/RamData.lean#L59) | §12 |
| [`Indexed.Data.Valid.arcs`](../DFVS/RamData.lean#L60) | §12 |
| [`Indexed.Data.rel`](../DFVS/RamData.lean#L62) | §12 |
| [`Indexed.Data.vol`](../DFVS/RamData.lean#L63) | §12 |
| [`Indexed.Data.tab`](../DFVS/RamData.lean#L65-L66) | §12 |
| [`Indexed.Data.materialize`](../DFVS/RamData.lean#L68) | [merge L55](merge.tex#L55) |
| [`Indexed.Data.graph`](../DFVS/RamData.lean#L70) | §12 |
| [`Indexed.Data.set_all`](../DFVS/RamData.lean#L72-L81) (private) · [statement](../DFVS/RamData.lean#L72-L73) · [proof](../DFVS/RamData.lean#L74-L81) | §12 |
| [`Indexed.Data.Valid.tab`](../DFVS/RamData.lean#L83-L86) · [statement](../DFVS/RamData.lean#L83-L84) · [proof](../DFVS/RamData.lean#L85-L86) | [indexed L114](indexed.tex#L114), [indexed L121](indexed.tex#L121) |
| [`Indexed.Data.Valid.materialize`](../DFVS/RamData.lean#L88-L89) · [statement](../DFVS/RamData.lean#L88-L89) · [proof](../DFVS/RamData.lean#L89) | §12 |
| [`Indexed.Data.time_tab`](../DFVS/RamData.lean#L91-L92) · [statement](../DFVS/RamData.lean#L91-L92) · [proof](../DFVS/RamData.lean#L92) | §12 |
| [`Indexed.Data.time_materialize`](../DFVS/RamData.lean#L94-L95) · [statement](../DFVS/RamData.lean#L94-L95) · [proof](../DFVS/RamData.lean#L95) | §12 |
| [`Indexed.Data.card`](../DFVS/RamData.lean#L97) | §12 |
| [`Indexed.Data.list`](../DFVS/RamData.lean#L99) | [guessinput L52](guessinput.tex#L52) |
| [`Indexed.Data.subset`](../DFVS/RamData.lean#L101) | §12 |
| [`Indexed.Data.find`](../DFVS/RamData.lean#L103) | §12 |
| [`Indexed.Data.isolate`](../DFVS/RamData.lean#L105-L107) | [isolate L53](isolate.tex#L53) |
| [`Indexed.Data.boundary`](../DFVS/RamData.lean#L109-L111) | [gates L79](gates.tex#L79) |
| [`Indexed.Data.time_card`](../DFVS/RamData.lean#L113) · [statement](../DFVS/RamData.lean#L113) · [proof](../DFVS/RamData.lean#L113) | §12 |
| [`Indexed.Data.time_list`](../DFVS/RamData.lean#L114) · [statement](../DFVS/RamData.lean#L114) · [proof](../DFVS/RamData.lean#L114) | §12 |
| [`Indexed.Data.time_subset`](../DFVS/RamData.lean#L115) · [statement](../DFVS/RamData.lean#L115) · [proof](../DFVS/RamData.lean#L115) | §12 |
| [`Indexed.Data.time_find`](../DFVS/RamData.lean#L116) · [statement](../DFVS/RamData.lean#L116) · [proof](../DFVS/RamData.lean#L116) | §12 |
| [`Indexed.Data.time_isolate`](../DFVS/RamData.lean#L117) · [statement](../DFVS/RamData.lean#L117) · [proof](../DFVS/RamData.lean#L117) | [indexed L134](indexed.tex#L134) |
| [`Indexed.Data.time_boundary`](../DFVS/RamData.lean#L118-L119) · [statement](../DFVS/RamData.lean#L118-L119) · [proof](../DFVS/RamData.lean#L119) | §12 |
| [`Indexed.Data.val_list`](../DFVS/RamData.lean#L120) · [statement](../DFVS/RamData.lean#L120) · [proof](../DFVS/RamData.lean#L120) | §12 |
| [`Indexed.Data.val_isolate`](../DFVS/RamData.lean#L121-L122) · [statement](../DFVS/RamData.lean#L121-L122) · [proof](../DFVS/RamData.lean#L122) | §12 |
| [`Indexed.Data.val_card`](../DFVS/RamData.lean#L124-L128) · [statement](../DFVS/RamData.lean#L124) · [proof](../DFVS/RamData.lean#L125-L128) | §12 |
| [`Indexed.Data.isolate_vol`](../DFVS/RamData.lean#L130-L133) · [statement](../DFVS/RamData.lean#L130) · [proof](../DFVS/RamData.lean#L131-L133) | §12 |
| [`Indexed.Data.Valid.isolate`](../DFVS/RamData.lean#L135-L138) · [statement](../DFVS/RamData.lean#L135-L136) · [proof](../DFVS/RamData.lean#L137-L138) | §12 |
| [`Indexed.Data.isolate_rel`](../DFVS/RamData.lean#L142-L147) · [statement](../DFVS/RamData.lean#L142) · [proof](../DFVS/RamData.lean#L143-L147) | [indexed L134](indexed.tex#L134) |
| [`Indexed.Data.subset_fold`](../DFVS/RamData.lean#L150-L155) (private) · [statement](../DFVS/RamData.lean#L150-L152) · [proof](../DFVS/RamData.lean#L153-L155) | §12 |
| [`Indexed.Data.Valid.subset`](../DFVS/RamData.lean#L157-L160) · [statement](../DFVS/RamData.lean#L157-L158) · [proof](../DFVS/RamData.lean#L159-L160) | §12 |
| [`Indexed.Data.first_hit`](../DFVS/RamData.lean#L163-L167) (private) · [statement](../DFVS/RamData.lean#L163-L164) · [proof](../DFVS/RamData.lean#L165-L167) | §12 |
| [`Indexed.Data.Valid.find`](../DFVS/RamData.lean#L169-L177) · [statement](../DFVS/RamData.lean#L169-L170) · [proof](../DFVS/RamData.lean#L171-L177) | §12 |
| [`Indexed.Data.Valid.list`](../DFVS/RamData.lean#L179-L182) · [statement](../DFVS/RamData.lean#L179-L180) · [proof](../DFVS/RamData.lean#L181-L182) | §12 |
| [`Indexed.Data.Valid.card`](../DFVS/RamData.lean#L184-L188) · [statement](../DFVS/RamData.lean#L184-L185) · [proof](../DFVS/RamData.lean#L186-L188) | §12 |
| [`Indexed.Data.Valid.count`](../DFVS/RamData.lean#L190-L196) · [statement](../DFVS/RamData.lean#L190) · [proof](../DFVS/RamData.lean#L191-L196) | §12 |
| [`Indexed.Data.Valid.vol`](../DFVS/RamData.lean#L198-L200) · [statement](../DFVS/RamData.lean#L198) · [proof](../DFVS/RamData.lean#L199-L200) | [indexed L83](indexed.tex#L83) |
| [`Indexed.Data.bd_fold`](../DFVS/RamData.lean#L204-L216) (private) · [statement](../DFVS/RamData.lean#L204-L206) · [proof](../DFVS/RamData.lean#L207-L216) | §12 |
| [`Indexed.Data.Valid.boundary`](../DFVS/RamData.lean#L218-L223) · [statement](../DFVS/RamData.lean#L218-L219) · [proof](../DFVS/RamData.lean#L220-L223) | [indexed L114](indexed.tex#L114), [indexed L121](indexed.tex#L121) |

### [RamLoad](../DFVS/RamLoad.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.vertices`](../DFVS/RamLoad.lean#L15-L19) | §12 |
| [`Indexed.Data.vertices_spec`](../DFVS/RamLoad.lean#L21-L34) · [statement](../DFVS/RamLoad.lean#L21-L23) · [proof](../DFVS/RamLoad.lean#L24-L34) | §12 |
| [`Indexed.Data.clearBit`](../DFVS/RamLoad.lean#L39) (private) | §12 |
| [`Indexed.Data.cleared`](../DFVS/RamLoad.lean#L41-L49) (private) · [statement](../DFVS/RamLoad.lean#L41-L42) · [proof](../DFVS/RamLoad.lean#L43-L49) | §12 |
| [`Indexed.Data.emit`](../DFVS/RamLoad.lean#L51-L52) (private) | §12 |
| [`Indexed.Data.emit_spec`](../DFVS/RamLoad.lean#L56-L95) (private) · [statement](../DFVS/RamLoad.lean#L56-L60) · [proof](../DFVS/RamLoad.lean#L61-L95) | §12 |
| [`Indexed.Data.loadFrom`](../DFVS/RamLoad.lean#L100-L105) | §12 |
| [`Indexed.Data.loadFrom_spec`](../DFVS/RamLoad.lean#L107-L122) · [statement](../DFVS/RamLoad.lean#L107-L110) · [proof](../DFVS/RamLoad.lean#L111-L122) | [indexed L86](indexed.tex#L86), [indexed L92](indexed.tex#L92) |
| [`Indexed.Data.load`](../DFVS/RamLoad.lean#L124) | §12 |
| [`Indexed.Data.load_valid`](../DFVS/RamLoad.lean#L126-L127) · [statement](../DFVS/RamLoad.lean#L126) · [proof](../DFVS/RamLoad.lean#L127) | §12 |
| [`Indexed.Data.load_rel`](../DFVS/RamLoad.lean#L129-L131) · [statement](../DFVS/RamLoad.lean#L129-L130) · [proof](../DFVS/RamLoad.lean#L131) | §12 |
| [`Indexed.Data.load_vol`](../DFVS/RamLoad.lean#L133-L135) · [statement](../DFVS/RamLoad.lean#L133-L134) · [proof](../DFVS/RamLoad.lean#L135) | §12 |
| [`Indexed.Data.load_time`](../DFVS/RamLoad.lean#L137-L140) · [statement](../DFVS/RamLoad.lean#L137-L138) · [proof](../DFVS/RamLoad.lean#L139-L140) | §12 |

### [RamSubsets](../DFVS/RamSubsets.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.enumSub`](../DFVS/RamSubsets.lean#L16-L21) | [indexed L138](indexed.tex#L138) |
| [`Indexed.Data.subsets`](../DFVS/RamSubsets.lean#L23-L25) | §12 |
| [`Indexed.Data.order`](../DFVS/RamSubsets.lean#L27-L29) | [interleave L66](interleave.tex#L66), [subsetloop L14](subsetloop.tex#L14) |
| [`Indexed.Data.length_order`](../DFVS/RamSubsets.lean#L31-L34) · [statement](../DFVS/RamSubsets.lean#L31) · [proof](../DFVS/RamSubsets.lean#L32-L34) | §12 |
| [`Indexed.Data.time_enumSub`](../DFVS/RamSubsets.lean#L36-L46) · [statement](../DFVS/RamSubsets.lean#L36-L38) · [proof](../DFVS/RamSubsets.lean#L39-L46) | §12 |
| [`Indexed.Data.time_subsets`](../DFVS/RamSubsets.lean#L48-L53) · [statement](../DFVS/RamSubsets.lean#L48-L50) · [proof](../DFVS/RamSubsets.lean#L51-L53) | [indexedsearch L92](indexedsearch.tex#L92) |
| [`Indexed.Data.Valid.enumSub`](../DFVS/RamSubsets.lean#L57-L62) · [statement](../DFVS/RamSubsets.lean#L57-L59) · [proof](../DFVS/RamSubsets.lean#L60-L62) | §12 |
| [`Indexed.Data.seq`](../DFVS/RamSubsets.lean#L64) | §12 |
| [`Indexed.Data.Valid.subsets`](../DFVS/RamSubsets.lean#L66-L68) · [statement](../DFVS/RamSubsets.lean#L66-L67) · [proof](../DFVS/RamSubsets.lean#L68) | [guesses L28](guesses.tex#L28) |
| [`Indexed.Data.read_inj`](../DFVS/RamSubsets.lean#L72-L73) · [statement](../DFVS/RamSubsets.lean#L72) · [proof](../DFVS/RamSubsets.lean#L73) | §12 |
| [`Indexed.Data.mem_order`](../DFVS/RamSubsets.lean#L75-L98) (private) · [statement](../DFVS/RamSubsets.lean#L75-L76) · [proof](../DFVS/RamSubsets.lean#L77-L98) | §12 |
| [`Indexed.Data.Valid.mem_seq`](../DFVS/RamSubsets.lean#L100-L104) · [statement](../DFVS/RamSubsets.lean#L100-L101) · [proof](../DFVS/RamSubsets.lean#L102-L104) | [indexedsearch L67](indexedsearch.tex#L67) |
| [`Indexed.Data.Valid.nodup_seq`](../DFVS/RamSubsets.lean#L106-L114) · [statement](../DFVS/RamSubsets.lean#L106-L107) · [proof](../DFVS/RamSubsets.lean#L108-L114) | §12 |
| [`Indexed.Data.chooseStep`](../DFVS/RamSubsets.lean#L119-L120) | §12 |
| [`Indexed.Data.select`](../DFVS/RamSubsets.lean#L122-L126) | [indexed L138](indexed.tex#L138) |
| [`Indexed.Data.select_stable`](../DFVS/RamSubsets.lean#L129-L133) (private) · [statement](../DFVS/RamSubsets.lean#L129-L130) · [proof](../DFVS/RamSubsets.lean#L131-L133) | §12 |
| [`Indexed.Data.select_at`](../DFVS/RamSubsets.lean#L136-L145) (private) · [statement](../DFVS/RamSubsets.lean#L136-L137) · [proof](../DFVS/RamSubsets.lean#L138-L145) | §12 |
| [`Indexed.Data.filter_fold`](../DFVS/RamSubsets.lean#L148-L153) (private) · [statement](../DFVS/RamSubsets.lean#L148-L150) · [proof](../DFVS/RamSubsets.lean#L151-L153) | §12 |
| [`Indexed.Data.selected`](../DFVS/RamSubsets.lean#L155-L156) | §12 |
| [`Indexed.Data.family`](../DFVS/RamSubsets.lean#L158-L159) | §12 |
| [`Indexed.Data.Valid.mem_family`](../DFVS/RamSubsets.lean#L161-L164) · [statement](../DFVS/RamSubsets.lean#L161-L162) · [proof](../DFVS/RamSubsets.lean#L163-L164) | §12 |
| [`Indexed.Data.Valid.select_exists`](../DFVS/RamSubsets.lean#L166-L176) · [statement](../DFVS/RamSubsets.lean#L166-L168) · [proof](../DFVS/RamSubsets.lean#L169-L176) | [indexed L148](indexed.tex#L148), [indexed L158](indexed.tex#L158) |
| [`Indexed.Data.time_select`](../DFVS/RamSubsets.lean#L179-L184) · [statement](../DFVS/RamSubsets.lean#L179-L181) · [proof](../DFVS/RamSubsets.lean#L182-L184) | [indexed L148](indexed.tex#L148), [indexed L158](indexed.tex#L158) |

## [13. An indexed flow program for cut queries](indexedflow.tex)

### [RamFlowBase](../DFVS/RamFlowBase.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.Enum.mk`](../DFVS/RamFlowBase.lean#L10) | §13 |
| [`RamFlow.Enum`](../DFVS/RamFlowBase.lean#L10-L12) | [indexedflow L16](indexedflow.tex#L16) |
| [`RamFlow.Enum.casesOn`](../DFVS/RamFlowBase.lean#L10-L12) | §13 |
| [`RamFlow.Enum.rec`](../DFVS/RamFlowBase.lean#L10-L12) | §13 |
| [`RamFlow.Enum.recOn`](../DFVS/RamFlowBase.lean#L10-L12) | §13 |
| [`RamFlow.Enum.nodup`](../DFVS/RamFlowBase.lean#L11) | §13 |
| [`RamFlow.Enum.all`](../DFVS/RamFlowBase.lean#L12) | §13 |
| [`RamFlow.Enum.length`](../DFVS/RamFlowBase.lean#L14-L18) · [statement](../DFVS/RamFlowBase.lean#L14-L15) · [proof](../DFVS/RamFlowBase.lean#L16-L18) | §13 |
| [`RamFlow.Correct`](../DFVS/RamFlowBase.lean#L21-L23) | §13 |
| [`RamFlow.Dart`](../DFVS/RamFlowBase.lean#L26) | §13 |
| [`RamFlow.Rows`](../DFVS/RamFlowBase.lean#L27) | §13 |
| [`RamFlow.Parent`](../DFVS/RamFlowBase.lean#L31) | §13 |
| [`RamFlow.Result.mk`](../DFVS/RamFlowBase.lean#L34) | §13 |
| [`RamFlow.Result.mk.noConfusion`](../DFVS/RamFlowBase.lean#L34) | §13 |
| [`RamFlow.Result`](../DFVS/RamFlowBase.lean#L34-L36) | §13 |
| [`RamFlow.Result.casesOn`](../DFVS/RamFlowBase.lean#L34-L36) | §13 |
| [`RamFlow.Result.noConfusion`](../DFVS/RamFlowBase.lean#L34-L36) | §13 |
| [`RamFlow.Result.rec`](../DFVS/RamFlowBase.lean#L34-L36) | §13 |
| [`RamFlow.Result.recOn`](../DFVS/RamFlowBase.lean#L34-L36) | §13 |
| [`RamFlow.Result.flow`](../DFVS/RamFlowBase.lean#L35) | §13 |
| [`RamFlow.Result.parent`](../DFVS/RamFlowBase.lean#L36) | §13 |
| [`RamFlow.Marks`](../DFVS/RamFlowBase.lean#L38-L39) | §13 |

### [RamFlowMachine](../DFVS/RamFlowMachine.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.origin`](../DFVS/RamFlowMachine.lean#L26-L27) | §13 |
| [`RamFlow.target`](../DFVS/RamFlowMachine.lean#L29-L30) | §13 |
| [`RamFlow.usable`](../DFVS/RamFlowMachine.lean#L32-L33) | §13 |
| [`RamFlow.write`](../DFVS/RamFlowMachine.lean#L37-L38) | §13 |
| [`RamFlow.prepend`](../DFVS/RamFlowMachine.lean#L40-L42) | §13 |
| [`RamFlow.loadWire`](../DFVS/RamFlowMachine.lean#L44-L45) | [flowrows L75](flowrows.tex#L75), [flowsetup L53](flowsetup.tex#L53) |
| [`RamFlow.Banks.mk`](../DFVS/RamFlowMachine.lean#L47) | §13 |
| [`RamFlow.Banks.mk.noConfusion`](../DFVS/RamFlowMachine.lean#L47) | §13 |
| [`RamFlow.Banks`](../DFVS/RamFlowMachine.lean#L47-L50) | [indexedflow L13](indexedflow.tex#L13) |
| [`RamFlow.Banks.casesOn`](../DFVS/RamFlowMachine.lean#L47-L50) | §13 |
| [`RamFlow.Banks.noConfusion`](../DFVS/RamFlowMachine.lean#L47-L50) | §13 |
| [`RamFlow.Banks.rec`](../DFVS/RamFlowMachine.lean#L47-L50) | §13 |
| [`RamFlow.Banks.recOn`](../DFVS/RamFlowMachine.lean#L47-L50) | §13 |
| [`RamFlow.Banks.rows`](../DFVS/RamFlowMachine.lean#L48) | §13 |
| [`RamFlow.Banks.flow`](../DFVS/RamFlowMachine.lean#L49) | §13 |
| [`RamFlow.Banks.parent`](../DFVS/RamFlowMachine.lean#L50) | §13 |
| [`RamFlow.addCell`](../DFVS/RamFlowMachine.lean#L55-L57) (private) | §13 |
| [`RamFlow.blank`](../DFVS/RamFlowMachine.lean#L59) | §13 |
| [`RamFlow.Pending`](../DFVS/RamFlowMachine.lean#L61) | §13 |
| [`RamFlow.PC`](../DFVS/RamFlowMachine.lean#L63-L70) | §13 |
| [`RamFlow.PC.casesOn`](../DFVS/RamFlowMachine.lean#L63-L70) | §13 |
| [`RamFlow.PC.ctorElim`](../DFVS/RamFlowMachine.lean#L63-L70) | §13 |
| [`RamFlow.PC.noConfusion`](../DFVS/RamFlowMachine.lean#L63-L70) | §13 |
| [`RamFlow.PC.rec`](../DFVS/RamFlowMachine.lean#L63-L70) | §13 |
| [`RamFlow.PC.recOn`](../DFVS/RamFlowMachine.lean#L63-L70) | §13 |
| [`RamFlow.PC.wipe`](../DFVS/RamFlowMachine.lean#L64) | §13 |
| [`RamFlow.PC.wipe.elim`](../DFVS/RamFlowMachine.lean#L64) | §13 |
| [`RamFlow.PC.wipe.noConfusion`](../DFVS/RamFlowMachine.lean#L64) | §13 |
| [`RamFlow.PC.load`](../DFVS/RamFlowMachine.lean#L65) | §13 |
| [`RamFlow.PC.load.elim`](../DFVS/RamFlowMachine.lean#L65) | §13 |
| [`RamFlow.PC.load.noConfusion`](../DFVS/RamFlowMachine.lean#L65) | §13 |
| [`RamFlow.PC.clear`](../DFVS/RamFlowMachine.lean#L66) | §13 |
| [`RamFlow.PC.clear.elim`](../DFVS/RamFlowMachine.lean#L66) | §13 |
| [`RamFlow.PC.clear.noConfusion`](../DFVS/RamFlowMachine.lean#L66) | §13 |
| [`RamFlow.PC.scan`](../DFVS/RamFlowMachine.lean#L67) | §13 |
| [`RamFlow.PC.scan.elim`](../DFVS/RamFlowMachine.lean#L67) | §13 |
| [`RamFlow.PC.scan.noConfusion`](../DFVS/RamFlowMachine.lean#L67) | §13 |
| [`RamFlow.PC.back`](../DFVS/RamFlowMachine.lean#L68) | §13 |
| [`RamFlow.PC.back.elim`](../DFVS/RamFlowMachine.lean#L68) | §13 |
| [`RamFlow.PC.back.noConfusion`](../DFVS/RamFlowMachine.lean#L68) | §13 |
| [`RamFlow.PC.send`](../DFVS/RamFlowMachine.lean#L69) | §13 |
| [`RamFlow.PC.send.elim`](../DFVS/RamFlowMachine.lean#L69) | §13 |
| [`RamFlow.PC.send.noConfusion`](../DFVS/RamFlowMachine.lean#L69) | §13 |
| [`RamFlow.PC.halt`](../DFVS/RamFlowMachine.lean#L70) | §13 |
| [`RamFlow.PC.halt.elim`](../DFVS/RamFlowMachine.lean#L70) | §13 |
| [`RamFlow.PC.halt.noConfusion`](../DFVS/RamFlowMachine.lean#L70) | §13 |
| [`RamFlow.State`](../DFVS/RamFlowMachine.lean#L73) | §13 |
| [`RamFlow.initial`](../DFVS/RamFlowMachine.lean#L75) | §13 |
| [`RamFlow.step`](../DFVS/RamFlowMachine.lean#L79-L107) | [flowrun L6](flowrun.tex#L6), [indexedflow L13](indexedflow.tex#L13), [indexedflow L23](indexedflow.tex#L23) |
| [`RamFlow.output`](../DFVS/RamFlowMachine.lean#L109-L111) | §13 |
| [`RamFlow.deadline`](../DFVS/RamFlowMachine.lean#L115) | §13 |
| [`RamFlow.run`](../DFVS/RamFlowMachine.lean#L117-L119) | [flowsetup L44](flowsetup.tex#L44) |
| [`RamFlow.solveWith`](../DFVS/RamFlowMachine.lean#L121-L122) | [netflow L57](netflow.tex#L57) |
| [`RamFlow.solve`](../DFVS/RamFlowMachine.lean#L124-L125) | §13 |
| [`RamFlow.reach`](../DFVS/RamFlowMachine.lean#L129-L130) | §13 |
| [`RamFlow.Within`](../DFVS/RamFlowMachine.lean#L133-L135) | §13 |
| [`RamFlow.Within.refl`](../DFVS/RamFlowMachine.lean#L140-L141) · [statement](../DFVS/RamFlowMachine.lean#L140) · [proof](../DFVS/RamFlowMachine.lean#L141) | §13 |
| [`RamFlow.Within.tick`](../DFVS/RamFlowMachine.lean#L143-L146) · [statement](../DFVS/RamFlowMachine.lean#L143-L144) · [proof](../DFVS/RamFlowMachine.lean#L145-L146) | §13 |
| [`RamFlow.Within.trans`](../DFVS/RamFlowMachine.lean#L148-L152) · [statement](../DFVS/RamFlowMachine.lean#L148-L149) · [proof](../DFVS/RamFlowMachine.lean#L150-L152) | §13 |
| [`RamFlow.Within.mono`](../DFVS/RamFlowMachine.lean#L154-L157) · [statement](../DFVS/RamFlowMachine.lean#L154-L155) · [proof](../DFVS/RamFlowMachine.lean#L156-L157) | §13 |

### [RamFlowBuild](../DFVS/RamFlowBuild.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.Indexed.mk`](../DFVS/RamFlowBuild.lean#L11) | §13 |
| [`RamFlow.Indexed`](../DFVS/RamFlowBuild.lean#L11-L13) | §13 |
| [`RamFlow.Indexed.casesOn`](../DFVS/RamFlowBuild.lean#L11-L13) | §13 |
| [`RamFlow.Indexed.rec`](../DFVS/RamFlowBuild.lean#L11-L13) | §13 |
| [`RamFlow.Indexed.recOn`](../DFVS/RamFlowBuild.lean#L11-L13) | §13 |
| [`RamFlow.Indexed.mem`](../DFVS/RamFlowBuild.lean#L12) | §13 |
| [`RamFlow.Indexed.total`](../DFVS/RamFlowBuild.lean#L13) | §13 |
| [`RamFlow.put_mem`](../DFVS/RamFlowBuild.lean#L16-L21) (private) · [statement](../DFVS/RamFlowBuild.lean#L16-L17) · [proof](../DFVS/RamFlowBuild.lean#L18-L21) | §13 |
| [`RamFlow.load_mem`](../DFVS/RamFlowBuild.lean#L24-L28) (private) · [statement](../DFVS/RamFlowBuild.lean#L24-L25) · [proof](../DFVS/RamFlowBuild.lean#L26-L28) | §13 |
| [`RamFlow.put_total`](../DFVS/RamFlowBuild.lean#L31-L39) (private) · [statement](../DFVS/RamFlowBuild.lean#L31-L32) · [proof](../DFVS/RamFlowBuild.lean#L33-L39) | §13 |
| [`RamFlow.wipe_steps`](../DFVS/RamFlowBuild.lean#L41-L56) (private) · [statement](../DFVS/RamFlowBuild.lean#L41-L44) · [proof](../DFVS/RamFlowBuild.lean#L45-L56) | §13 |
| [`RamFlow.load_steps`](../DFVS/RamFlowBuild.lean#L58-L82) (private) · [statement](../DFVS/RamFlowBuild.lean#L58-L64) · [proof](../DFVS/RamFlowBuild.lean#L65-L82) | §13 |
| [`RamFlow.setup_steps`](../DFVS/RamFlowBuild.lean#L84-L97) · [statement](../DFVS/RamFlowBuild.lean#L84-L88) · [proof](../DFVS/RamFlowBuild.lean#L89-L97) | [indexedflow L32](indexedflow.tex#L32), [indexedflow L41](indexedflow.tex#L41) |
| [`RamFlow.clear_steps`](../DFVS/RamFlowBuild.lean#L99-L115) (private) · [statement](../DFVS/RamFlowBuild.lean#L99-L103) · [proof](../DFVS/RamFlowBuild.lean#L104-L115) | §13 |
| [`RamFlow.root`](../DFVS/RamFlowBuild.lean#L117-L118) | §13 |
| [`RamFlow.init_search`](../DFVS/RamFlowBuild.lean#L120-L127) · [statement](../DFVS/RamFlowBuild.lean#L120-L123) · [proof](../DFVS/RamFlowBuild.lean#L124-L127) | [indexedflow L51](indexedflow.tex#L51) |

### [RamFlowSearch](../DFVS/RamFlowSearch.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.Good.mk`](../DFVS/RamFlowSearch.lean#L19) | §13 |
| [`RamFlow.Good`](../DFVS/RamFlowSearch.lean#L19-L24) | §13 |
| [`RamFlow.Good.casesOn`](../DFVS/RamFlowSearch.lean#L19-L24) | §13 |
| [`RamFlow.Good.rec`](../DFVS/RamFlowSearch.lean#L19-L24) | §13 |
| [`RamFlow.Good.recOn`](../DFVS/RamFlowSearch.lean#L19-L24) | §13 |
| [`RamFlow.Good.source`](../DFVS/RamFlowSearch.lean#L20) | §13 |
| [`RamFlow.Good.trail`](../DFVS/RamFlowSearch.lean#L21) | §13 |
| [`RamFlow.Good.origin_marked`](../DFVS/RamFlowSearch.lean#L22) | §13 |
| [`RamFlow.Good.pending`](../DFVS/RamFlowSearch.lean#L23) | §13 |
| [`RamFlow.Good.complete`](../DFVS/RamFlowSearch.lean#L26-L39) · [statement](../DFVS/RamFlowSearch.lean#L26) · [proof](../DFVS/RamFlowSearch.lean#L27-L39) | [indexedflow L66](indexedflow.tex#L66) |
| [`RamFlow.Good.pop`](../DFVS/RamFlowSearch.lean#L41-L42) · [statement](../DFVS/RamFlowSearch.lean#L41) · [proof](../DFVS/RamFlowSearch.lean#L42) | §13 |
| [`RamFlow.tail_mem`](../DFVS/RamFlowSearch.lean#L44-L46) (private) · [statement](../DFVS/RamFlowSearch.lean#L44-L45) · [proof](../DFVS/RamFlowSearch.lean#L46) | §13 |
| [`RamFlow.Good.skip`](../DFVS/RamFlowSearch.lean#L48-L55) · [statement](../DFVS/RamFlowSearch.lean#L48-L50) · [proof](../DFVS/RamFlowSearch.lean#L51-L55) | [indexedflow L63](indexedflow.tex#L63) |
| [`RamFlow.root_iff`](../DFVS/RamFlowSearch.lean#L60-L61) (private) · [statement](../DFVS/RamFlowSearch.lean#L60) · [proof](../DFVS/RamFlowSearch.lean#L61) | §13 |
| [`RamFlow.Indexed.good`](../DFVS/RamFlowSearch.lean#L63-L71) · [statement](../DFVS/RamFlowSearch.lean#L63) · [proof](../DFVS/RamFlowSearch.lean#L64-L71) | §13 |
| [`RamFlow.Good.push`](../DFVS/RamFlowSearch.lean#L73-L106) · [statement](../DFVS/RamFlowSearch.lean#L73-L75) · [proof](../DFVS/RamFlowSearch.lean#L76-L106) | [indexedflow L63](indexedflow.tex#L63) |
| [`RamFlow.unseen`](../DFVS/RamFlowSearch.lean#L108-L109) (private) | §13 |
| [`RamFlow.potential`](../DFVS/RamFlowSearch.lean#L111-L112) (private) | §13 |
| [`RamFlow.transfer`](../DFVS/RamFlowSearch.lean#L114-L123) (private) · [statement](../DFVS/RamFlowSearch.lean#L114-L115) · [proof](../DFVS/RamFlowSearch.lean#L116-L123) | §13 |
| [`RamFlow.initial_potential`](../DFVS/RamFlowSearch.lean#L125-L133) (private) · [statement](../DFVS/RamFlowSearch.lean#L125-L126) · [proof](../DFVS/RamFlowSearch.lean#L127-L133) | §13 |
| [`RamFlow.scan_steps`](../DFVS/RamFlowSearch.lean#L137-L172) (private) · [statement](../DFVS/RamFlowSearch.lean#L137-L140) · [proof](../DFVS/RamFlowSearch.lean#L141-L172) | §13 |
| [`RamFlow.search_steps`](../DFVS/RamFlowSearch.lean#L175-L182) · [statement](../DFVS/RamFlowSearch.lean#L175-L179) · [proof](../DFVS/RamFlowSearch.lean#L180-L182) | [indexedflow L32](indexedflow.tex#L32), [indexedflow L41](indexedflow.tex#L41) |

### [RamFlowPath](../DFVS/RamFlowPath.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.arc_iff`](../DFVS/RamFlowPath.lean#L17-L25) · [statement](../DFVS/RamFlowPath.lean#L17-L18) · [proof](../DFVS/RamFlowPath.lean#L19-L25) | §13 |
| [`RamFlow.Trail`](../DFVS/RamFlowPath.lean#L29-L34) | §13 |
| [`RamFlow.Trail.casesOn`](../DFVS/RamFlowPath.lean#L29-L34) | §13 |
| [`RamFlow.Trail.rec`](../DFVS/RamFlowPath.lean#L29-L34) | §13 |
| [`RamFlow.Trail.recOn`](../DFVS/RamFlowPath.lean#L29-L34) | §13 |
| [`RamFlow.Trail.root`](../DFVS/RamFlowPath.lean#L30) | §13 |
| [`RamFlow.Trail.next`](../DFVS/RamFlowPath.lean#L31-L34) | §13 |
| [`RamFlow.Trail.marked`](../DFVS/RamFlowPath.lean#L36-L43) · [statement](../DFVS/RamFlowPath.lean#L36) · [proof](../DFVS/RamFlowPath.lean#L37-L43) | §13 |
| [`RamFlow.Trail.keep`](../DFVS/RamFlowPath.lean#L45-L50) · [statement](../DFVS/RamFlowPath.lean#L45-L46) · [proof](../DFVS/RamFlowPath.lean#L47-L50) | §13 |
| [`RamFlow.Trail.can`](../DFVS/RamFlowPath.lean#L52-L55) · [statement](../DFVS/RamFlowPath.lean#L52) · [proof](../DFVS/RamFlowPath.lean#L53-L55) | §13 |
| [`RamFlow.move`](../DFVS/RamFlowPath.lean#L59-L69) (private) · [statement](../DFVS/RamFlowPath.lean#L59-L62) · [proof](../DFVS/RamFlowPath.lean#L63-L69) | §13 |
| [`RamFlow.Trail.replay`](../DFVS/RamFlowPath.lean#L74-L94) · [statement](../DFVS/RamFlowPath.lean#L74-L79) · [proof](../DFVS/RamFlowPath.lean#L80-L94) | [indexedflow L83](indexedflow.tex#L83), [indexedflow L90](indexedflow.tex#L90) |

### [RamFlow](../DFVS/RamFlow.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.Within.halt`](../DFVS/RamFlow.lean#L23-L28) · [statement](../DFVS/RamFlow.lean#L23-L25) · [proof](../DFVS/RamFlow.lean#L26-L28) | §13 |
| [`RamFlow.deadline_le`](../DFVS/RamFlow.lean#L32-L38) · [statement](../DFVS/RamFlow.lean#L32-L33) · [proof](../DFVS/RamFlow.lean#L34-L38) | [indexedflow L135](indexedflow.tex#L135) |
| [`RamFlow.reach_run`](../DFVS/RamFlow.lean#L44-L55) · [statement](../DFVS/RamFlow.lean#L44-L46) · [proof](../DFVS/RamFlow.lean#L47-L55) | [indexedflow L142](indexedflow.tex#L142), [netflow L66](netflow.tex#L66) |
| [`RamFlow.reach_spec`](../DFVS/RamFlow.lean#L57-L61) · [statement](../DFVS/RamFlow.lean#L57-L58) · [proof](../DFVS/RamFlow.lean#L59-L61) | §13 |
| [`RamFlow.reverse_spec`](../DFVS/RamFlow.lean#L65-L67) · [statement](../DFVS/RamFlow.lean#L65-L66) · [proof](../DFVS/RamFlow.lean#L67) | [indexedflow L145](indexedflow.tex#L145) |
| [`RamFlow.Certificate.mk`](../DFVS/RamFlow.lean#L73) | §13 |
| [`RamFlow.Certificate`](../DFVS/RamFlow.lean#L73-L77) | §13 |
| [`RamFlow.Certificate.casesOn`](../DFVS/RamFlow.lean#L73-L77) | §13 |
| [`RamFlow.Certificate.rec`](../DFVS/RamFlow.lean#L73-L77) | §13 |
| [`RamFlow.Certificate.recOn`](../DFVS/RamFlow.lean#L73-L77) | §13 |
| [`RamFlow.Certificate.feasible`](../DFVS/RamFlow.lean#L74) | §13 |
| [`RamFlow.Certificate.marks`](../DFVS/RamFlow.lean#L75) | §13 |
| [`RamFlow.Certificate.blocked`](../DFVS/RamFlow.lean#L76) | §13 |
| [`RamFlow.Certificate.lower`](../DFVS/RamFlow.lean#L77) | §13 |
| [`RamFlow.execute_steps`](../DFVS/RamFlow.lean#L80-L128) (private) · [statement](../DFVS/RamFlow.lean#L80-L84) · [proof](../DFVS/RamFlow.lean#L85-L128) | §13 |
| [`RamFlow.run_spec`](../DFVS/RamFlow.lean#L132-L138) · [statement](../DFVS/RamFlow.lean#L132-L134) · [proof](../DFVS/RamFlow.lean#L135-L138) | [indexedflow L109](indexedflow.tex#L109), [indexedflow L121](indexedflow.tex#L121), [netflow L55](netflow.tex#L55) |
| [`RamFlow.solveWith_spec`](../DFVS/RamFlow.lean#L140-L156) · [statement](../DFVS/RamFlow.lean#L140-L142) · [proof](../DFVS/RamFlow.lean#L143-L156) | [indexedflow L109](indexedflow.tex#L109), [indexedflow L121](indexedflow.tex#L121) |
| [`RamFlow.solve_spec`](../DFVS/RamFlow.lean#L158-L160) · [statement](../DFVS/RamFlow.lean#L158-L159) · [proof](../DFVS/RamFlow.lean#L160) | §13 |

### [RamFlowStorage](../DFVS/RamFlowStorage.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.Oriented`](../DFVS/RamFlowStorage.lean#L19-L20) | §13 |
| [`RamFlow.ParentsAt`](../DFVS/RamFlowStorage.lean#L22-L23) | §13 |
| [`RamFlow.cells`](../DFVS/RamFlowStorage.lean#L27) | §13 |
| [`RamFlow.Oriented.prepend`](../DFVS/RamFlowStorage.lean#L30-L40) · [statement](../DFVS/RamFlowStorage.lean#L30-L31) · [proof](../DFVS/RamFlowStorage.lean#L32-L40) | §13 |
| [`RamFlow.cells_prepend`](../DFVS/RamFlowStorage.lean#L42-L51) · [statement](../DFVS/RamFlowStorage.lean#L42-L43) · [proof](../DFVS/RamFlowStorage.lean#L44-L51) | §13 |
| [`RamFlow.ParentsAt.reset`](../DFVS/RamFlowStorage.lean#L54-L60) · [statement](../DFVS/RamFlowStorage.lean#L54-L55) · [proof](../DFVS/RamFlowStorage.lean#L56-L60) | §13 |
| [`RamFlow.ParentsAt.push`](../DFVS/RamFlowStorage.lean#L63-L71) · [statement](../DFVS/RamFlowStorage.lean#L63-L64) · [proof](../DFVS/RamFlowStorage.lean#L65-L71) | §13 |
| [`RamFlow.space`](../DFVS/RamFlowStorage.lean#L74-L75) | §13 |
| [`RamFlow.transfer`](../DFVS/RamFlowStorage.lean#L77-L86) (private) · [statement](../DFVS/RamFlowStorage.lean#L77-L78) · [proof](../DFVS/RamFlowStorage.lean#L79-L86) | §13 |
| [`RamFlow.StackSafe.mk`](../DFVS/RamFlowStorage.lean#L88) | §13 |
| [`RamFlow.StackSafe`](../DFVS/RamFlowStorage.lean#L88-L93) | §13 |
| [`RamFlow.StackSafe.casesOn`](../DFVS/RamFlowStorage.lean#L88-L93) | §13 |
| [`RamFlow.StackSafe.rec`](../DFVS/RamFlowStorage.lean#L88-L93) | §13 |
| [`RamFlow.StackSafe.recOn`](../DFVS/RamFlowStorage.lean#L88-L93) | §13 |
| [`RamFlow.StackSafe.trail`](../DFVS/RamFlowStorage.lean#L90) | §13 |
| [`RamFlow.StackSafe.frame`](../DFVS/RamFlowStorage.lean#L91) | §13 |
| [`RamFlow.StackSafe.depth`](../DFVS/RamFlowStorage.lean#L92) | §13 |
| [`RamFlow.StackSafe.darts`](../DFVS/RamFlowStorage.lean#L93) | §13 |
| [`RamFlow.StackSafe.init`](../DFVS/RamFlowStorage.lean#L95-L114) · [statement](../DFVS/RamFlowStorage.lean#L95-L96) · [proof](../DFVS/RamFlowStorage.lean#L97-L114) | §13 |
| [`RamFlow.StackSafe.pop`](../DFVS/RamFlowStorage.lean#L116-L121) · [statement](../DFVS/RamFlowStorage.lean#L116-L117) · [proof](../DFVS/RamFlowStorage.lean#L118-L121) | §13 |
| [`RamFlow.StackSafe.advance`](../DFVS/RamFlowStorage.lean#L123-L133) · [statement](../DFVS/RamFlowStorage.lean#L123-L124) · [proof](../DFVS/RamFlowStorage.lean#L125-L133) | §13 |
| [`RamFlow.StackSafe.push`](../DFVS/RamFlowStorage.lean#L135-L164) · [statement](../DFVS/RamFlowStorage.lean#L135-L137) · [proof](../DFVS/RamFlowStorage.lean#L138-L164) | [indexedflow L254](indexedflow.tex#L254) |
| [`RamFlow.Replay`](../DFVS/RamFlowStorage.lean#L169-L171) | §13 |
| [`RamFlow.BackSafe`](../DFVS/RamFlowStorage.lean#L175-L178) | §13 |
| [`RamFlow.next_replay`](../DFVS/RamFlowStorage.lean#L181-L194) (private) · [statement](../DFVS/RamFlowStorage.lean#L181-L184) · [proof](../DFVS/RamFlowStorage.lean#L185-L194) | §13 |
| [`RamFlow.write_safe`](../DFVS/RamFlowStorage.lean#L197-L207) · [statement](../DFVS/RamFlowStorage.lean#L197-L198) · [proof](../DFVS/RamFlowStorage.lean#L199-L207) | [indexedflow L267](indexedflow.tex#L267) |
| [`RamFlow.BackSafe.next`](../DFVS/RamFlowStorage.lean#L210-L225) · [statement](../DFVS/RamFlowStorage.lean#L210-L213) · [proof](../DFVS/RamFlowStorage.lean#L214-L225) | §13 |

### [RamFlowSafety](../DFVS/RamFlowSafety.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.Phase`](../DFVS/RamFlowSafety.lean#L16-L23) | §13 |
| [`RamFlow.Safe.mk`](../DFVS/RamFlowSafety.lean#L25) | §13 |
| [`RamFlow.Safe`](../DFVS/RamFlowSafety.lean#L25-L31) | [flowscan L5](flowscan.tex#L5), [flowsetup L45](flowsetup.tex#L45) |
| [`RamFlow.Safe.casesOn`](../DFVS/RamFlowSafety.lean#L25-L31) | §13 |
| [`RamFlow.Safe.rec`](../DFVS/RamFlowSafety.lean#L25-L31) | §13 |
| [`RamFlow.Safe.recOn`](../DFVS/RamFlowSafety.lean#L25-L31) | §13 |
| [`RamFlow.Safe.counter`](../DFVS/RamFlowSafety.lean#L26) | §13 |
| [`RamFlow.Safe.flow`](../DFVS/RamFlowSafety.lean#L27) | §13 |
| [`RamFlow.Safe.parents`](../DFVS/RamFlowSafety.lean#L28) | §13 |
| [`RamFlow.Safe.table`](../DFVS/RamFlowSafety.lean#L29) | §13 |
| [`RamFlow.Safe.storage`](../DFVS/RamFlowSafety.lean#L30) | §13 |
| [`RamFlow.Safe.phase`](../DFVS/RamFlowSafety.lean#L31) | §13 |
| [`RamFlow.safe_initial`](../DFVS/RamFlowSafety.lean#L36-L41) · [statement](../DFVS/RamFlowSafety.lean#L36-L37) · [proof](../DFVS/RamFlowSafety.lean#L38-L41) | §13 |
| [`RamFlow.clear_entry`](../DFVS/RamFlowSafety.lean#L43-L45) (private) · [statement](../DFVS/RamFlowSafety.lean#L43-L44) · [proof](../DFVS/RamFlowSafety.lean#L45) | §13 |
| [`RamFlow.depart`](../DFVS/RamFlowSafety.lean#L47-L60) (private) · [statement](../DFVS/RamFlowSafety.lean#L47-L49) · [proof](../DFVS/RamFlowSafety.lean#L50-L60) | §13 |
| [`RamFlow.Safe.step`](../DFVS/RamFlowSafety.lean#L62-L143) · [statement](../DFVS/RamFlowSafety.lean#L62-L64) · [proof](../DFVS/RamFlowSafety.lean#L65-L143) | [flowrun L23](flowrun.tex#L23) |
| [`RamFlow.safe_iterate`](../DFVS/RamFlowSafety.lean#L148-L155) · [statement](../DFVS/RamFlowSafety.lean#L148-L150) · [proof](../DFVS/RamFlowSafety.lean#L151-L155) | [flowsetup L61](flowsetup.tex#L61), [indexedflow L225](indexedflow.tex#L225), [indexedflow L237](indexedflow.tex#L237) |

### [RamFlowWords](../DFVS/RamFlowWords.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamFlow.parentCode`](../DFVS/RamFlowWords.lean#L22-L25) | §13 |
| [`RamFlow.parentCode_le`](../DFVS/RamFlowWords.lean#L27-L33) · [statement](../DFVS/RamFlowWords.lean#L27-L28) · [proof](../DFVS/RamFlowWords.lean#L29-L33) | [indexedflow L291](indexedflow.tex#L291) |
| [`RamFlow.parentCode_injective`](../DFVS/RamFlowWords.lean#L35-L37) · [statement](../DFVS/RamFlowWords.lean#L35) · [proof](../DFVS/RamFlowWords.lean#L36-L37) | [indexedflow L290](indexedflow.tex#L290) |
| [`RamFlow.ControlFits`](../DFVS/RamFlowWords.lean#L44-L54) | §13 |
| [`RamFlow.Safe.control`](../DFVS/RamFlowWords.lean#L56-L84) · [statement](../DFVS/RamFlowWords.lean#L56-L57) · [proof](../DFVS/RamFlowWords.lean#L58-L84) | [flowscan L6](flowscan.tex#L6), [indexedflow L225](indexedflow.tex#L225), [indexedflow L237](indexedflow.tex#L237) |
| [`RamFlow.Fits.mk`](../DFVS/RamFlowWords.lean#L88) | §13 |
| [`RamFlow.Fits`](../DFVS/RamFlowWords.lean#L88-L100) | §13 |
| [`RamFlow.Fits.casesOn`](../DFVS/RamFlowWords.lean#L88-L100) | §13 |
| [`RamFlow.Fits.rec`](../DFVS/RamFlowWords.lean#L88-L100) | §13 |
| [`RamFlow.Fits.recOn`](../DFVS/RamFlowWords.lean#L88-L100) | §13 |
| [`RamFlow.Fits.nodes`](../DFVS/RamFlowWords.lean#L90) | §13 |
| [`RamFlow.Fits.darts`](../DFVS/RamFlowWords.lean#L91) | §13 |
| [`RamFlow.Fits.names`](../DFVS/RamFlowWords.lean#L92) | §13 |
| [`RamFlow.Fits.codes`](../DFVS/RamFlowWords.lean#L93) | §13 |
| [`RamFlow.Fits.budget`](../DFVS/RamFlowWords.lean#L94) | §13 |
| [`RamFlow.Fits.clock`](../DFVS/RamFlowWords.lean#L95) | §13 |
| [`RamFlow.Fits.capacity`](../DFVS/RamFlowWords.lean#L96) | §13 |
| [`RamFlow.Fits.initialFlow`](../DFVS/RamFlowWords.lean#L97) | §13 |
| [`RamFlow.Fits.live`](../DFVS/RamFlowWords.lean#L98) | §13 |
| [`RamFlow.fits_of_deadline`](../DFVS/RamFlowWords.lean#L102-L120) · [statement](../DFVS/RamFlowWords.lean#L102-L105) · [proof](../DFVS/RamFlowWords.lean#L106-L120) | §13 |
| [`RamFlow.Fits.bank_words`](../DFVS/RamFlowWords.lean#L122-L131) · [statement](../DFVS/RamFlowWords.lean#L122-L127) · [proof](../DFVS/RamFlowWords.lean#L128-L131) | [indexedflow L301](indexedflow.tex#L301) |
| [`Indexed.Data.flowWidth`](../DFVS/RamFlowWords.lean#L140) | §13 |
| [`Indexed.Data.flowWidth_le`](../DFVS/RamFlowWords.lean#L142-L145) · [statement](../DFVS/RamFlowWords.lean#L142) · [proof](../DFVS/RamFlowWords.lean#L143-L145) | [indexedflow L271](indexedflow.tex#L271), [indexedflow L281](indexedflow.tex#L281) |
| [`Indexed.Data.flowWidth_fit`](../DFVS/RamFlowWords.lean#L147-L156) · [statement](../DFVS/RamFlowWords.lean#L147) · [proof](../DFVS/RamFlowWords.lean#L148-L156) | [indexedflow L296](indexedflow.tex#L296) |
| [`Indexed.Data.net_deadline`](../DFVS/RamFlowWords.lean#L161-L171) (private) · [statement](../DFVS/RamFlowWords.lean#L161-L162) · [proof](../DFVS/RamFlowWords.lean#L163-L171) | §13 |
| [`Indexed.Data.Valid.flow_words`](../DFVS/RamFlowWords.lean#L175-L198) · [statement](../DFVS/RamFlowWords.lean#L175-L182) · [proof](../DFVS/RamFlowWords.lean#L183-L198) | [indexedflow L271](indexedflow.tex#L271), [indexedflow L281](indexedflow.tex#L281) |

### [RamNetBase](../DFVS/RamNetBase.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.nodes`](../DFVS/RamNetBase.lean#L16-L17) | [indexedflow L154](indexedflow.tex#L154), [netnodes L25](netnodes.tex#L25) |
| [`Indexed.Data.nodes_time`](../DFVS/RamNetBase.lean#L19-L21) · [statement](../DFVS/RamNetBase.lean#L19) · [proof](../DFVS/RamNetBase.lean#L20-L21) | [indexedflow L200](indexedflow.tex#L200) |
| [`Indexed.Data.nodes_length`](../DFVS/RamNetBase.lean#L23-L29) · [statement](../DFVS/RamNetBase.lean#L23) · [proof](../DFVS/RamNetBase.lean#L24-L29) | §13 |
| [`Indexed.Data.mem_nodes`](../DFVS/RamNetBase.lean#L31-L41) (private) · [statement](../DFVS/RamNetBase.lean#L31-L32) · [proof](../DFVS/RamNetBase.lean#L33-L41) | §13 |
| [`Indexed.Data.nodup_all`](../DFVS/RamNetBase.lean#L43-L48) (private) · [statement](../DFVS/RamNetBase.lean#L43-L44) · [proof](../DFVS/RamNetBase.lean#L45-L48) | §13 |
| [`Indexed.Data.Valid.nodes_enum`](../DFVS/RamNetBase.lean#L52-L62) · [statement](../DFVS/RamNetBase.lean#L52) · [proof](../DFVS/RamNetBase.lean#L53-L62) | [indexedflow L167](indexedflow.tex#L167) |
| [`Indexed.Data.arcWire`](../DFVS/RamNetBase.lean#L64-L65) (private) | §13 |
| [`Indexed.Data.arcWires`](../DFVS/RamNetBase.lean#L67-L71) (private) | §13 |
| [`Indexed.Data.arcs_time`](../DFVS/RamNetBase.lean#L73-L80) (private) · [statement](../DFVS/RamNetBase.lean#L73-L74) · [proof](../DFVS/RamNetBase.lean#L75-L80) | §13 |
| [`Indexed.Data.arcs_length`](../DFVS/RamNetBase.lean#L82-L88) (private) · [statement](../DFVS/RamNetBase.lean#L82-L83) · [proof](../DFVS/RamNetBase.lean#L84-L88) | §13 |
| [`Indexed.Data.arc_mem`](../DFVS/RamNetBase.lean#L90-L98) (private) · [statement](../DFVS/RamNetBase.lean#L90-L91) · [proof](../DFVS/RamNetBase.lean#L92-L98) | §13 |
| [`Indexed.Data.vertexWires`](../DFVS/RamNetBase.lean#L100-L102) (private) | §13 |
| [`Indexed.Data.wires`](../DFVS/RamNetBase.lean#L104-L106) | [indexedflow L154](indexedflow.tex#L154) |
| [`Indexed.Data.wires_time`](../DFVS/RamNetBase.lean#L108-L111) · [statement](../DFVS/RamNetBase.lean#L108) · [proof](../DFVS/RamNetBase.lean#L109-L111) | [indexedflow L201](indexedflow.tex#L201) |
| [`Indexed.Data.wires_length`](../DFVS/RamNetBase.lean#L113-L123) · [statement](../DFVS/RamNetBase.lean#L113) · [proof](../DFVS/RamNetBase.lean#L114-L123) | §13 |
| [`Indexed.Data.move_disj`](../DFVS/RamNetBase.lean#L125-L127) (private) · [statement](../DFVS/RamNetBase.lean#L125-L126) · [proof](../DFVS/RamNetBase.lean#L127) | §13 |
| [`Indexed.Data.wires_mem`](../DFVS/RamNetBase.lean#L129-L137) (private) · [statement](../DFVS/RamNetBase.lean#L129-L130) · [proof](../DFVS/RamNetBase.lean#L131-L137) | §13 |
| [`Indexed.Data.Valid.wires_enum`](../DFVS/RamNetBase.lean#L139-L151) · [statement](../DFVS/RamNetBase.lean#L139) · [proof](../DFVS/RamNetBase.lean#L140-L151) | [indexedflow L168](indexedflow.tex#L168) |
| [`Indexed.Data.wireAt`](../DFVS/RamNetBase.lean#L155-L162) | [netbuild L25](netbuild.tex#L25), [netmasks L6](netmasks.tex#L6), [netvertex L20](netvertex.tex#L20) |
| [`Indexed.Data.net`](../DFVS/RamNetBase.lean#L164-L170) | [netbuild L5](netbuild.tex#L5), [netmasks L4](netmasks.tex#L4) |
| [`Indexed.Data.net_eq`](../DFVS/RamNetBase.lean#L172-L181) · [statement](../DFVS/RamNetBase.lean#L172-L174) · [proof](../DFVS/RamNetBase.lean#L175-L181) | [indexedflow L161](indexedflow.tex#L161) |
| [`Indexed.Data.Tables`](../DFVS/RamNetBase.lean#L183) | §13 |
| [`Indexed.Data.TablesSpec.mk`](../DFVS/RamNetBase.lean#L185) | §13 |
| [`Indexed.Data.TablesSpec`](../DFVS/RamNetBase.lean#L185-L190) | §13 |
| [`Indexed.Data.TablesSpec.casesOn`](../DFVS/RamNetBase.lean#L185-L190) | §13 |
| [`Indexed.Data.TablesSpec.rec`](../DFVS/RamNetBase.lean#L185-L190) | §13 |
| [`Indexed.Data.TablesSpec.recOn`](../DFVS/RamNetBase.lean#L185-L190) | §13 |
| [`Indexed.Data.TablesSpec.fail`](../DFVS/RamNetBase.lean#L187) | §13 |
| [`Indexed.Data.TablesSpec.ok`](../DFVS/RamNetBase.lean#L188) | §13 |

### [RamNet](../DFVS/RamNet.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.loops`](../DFVS/RamNet.lean#L23-L28) (private) | §13 |
| [`Indexed.Data.loops_val`](../DFVS/RamNet.lean#L30-L32) (private) · [statement](../DFVS/RamNet.lean#L30-L31) · [proof](../DFVS/RamNet.lean#L32) | §13 |
| [`Indexed.Data.loops_time`](../DFVS/RamNet.lean#L34-L38) (private) · [statement](../DFVS/RamNet.lean#L34-L36) · [proof](../DFVS/RamNet.lean#L37-L38) | [indexedflow L204](indexedflow.tex#L204) |
| [`Indexed.Data.tablesFrom`](../DFVS/RamNet.lean#L44-L51) (private) | §13 |
| [`Indexed.Data.tablesFrom_val`](../DFVS/RamNet.lean#L53-L62) (private) · [statement](../DFVS/RamNet.lean#L53-L57) · [proof](../DFVS/RamNet.lean#L58-L62) | §13 |
| [`Indexed.Data.tablesFrom_spec`](../DFVS/RamNet.lean#L64-L79) (private) · [statement](../DFVS/RamNet.lean#L64-L66) · [proof](../DFVS/RamNet.lean#L67-L79) | §13 |
| [`Indexed.Data.tablesFrom_time`](../DFVS/RamNet.lean#L81-L91) (private) · [statement](../DFVS/RamNet.lean#L81-L85) · [proof](../DFVS/RamNet.lean#L86-L91) | §13 |
| [`Indexed.Data.flowTables`](../DFVS/RamNet.lean#L95-L98) | [flowfee L17](flowfee.tex#L17), [indexedflow L184](indexedflow.tex#L184), [netbuild L62](netbuild.tex#L62), [netflow L26](netflow.tex#L26) |
| [`Indexed.Data.Valid.flowTables_spec`](../DFVS/RamNet.lean#L100-L104) · [statement](../DFVS/RamNet.lean#L100-L102) · [proof](../DFVS/RamNet.lean#L103-L104) | [indexedflow L185](indexedflow.tex#L185), [netflow L78](netflow.tex#L78), [rootquery L32](rootquery.tex#L32) |
| [`Indexed.Data.split_deadline`](../DFVS/RamNet.lean#L107-L114) (private) · [statement](../DFVS/RamNet.lean#L107-L108) · [proof](../DFVS/RamNet.lean#L109-L114) | §13 |
| [`Indexed.Data.flowTables_bound`](../DFVS/RamNet.lean#L118-L132) · [statement](../DFVS/RamNet.lean#L118-L119) · [proof](../DFVS/RamNet.lean#L120-L132) | [indexedflow L212](indexedflow.tex#L212) |
| [`Indexed.Data.Valid.flowTables_time`](../DFVS/RamNet.lean#L134-L137) · [statement](../DFVS/RamNet.lean#L134-L136) · [proof](../DFVS/RamNet.lean#L137) | §13 |
| [`Indexed.Data.query`](../DFVS/RamNet.lean#L141-L147) | [indexedflow L173](indexedflow.tex#L173) |
| [`Indexed.Data.Valid.query_time`](../DFVS/RamNet.lean#L149-L157) · [statement](../DFVS/RamNet.lean#L149-L151) · [proof](../DFVS/RamNet.lean#L152-L157) | [indexedflow L171](indexedflow.tex#L171), [indexedflow L179](indexedflow.tex#L179) |
| [`Indexed.Data.query_of_blocked`](../DFVS/RamNet.lean#L165-L182) (private) · [statement](../DFVS/RamNet.lean#L165-L166) · [proof](../DFVS/RamNet.lean#L167-L182) | [indexedflow L193](indexedflow.tex#L193) |
| [`Indexed.Data.Valid.query_val`](../DFVS/RamNet.lean#L188-L214) · [statement](../DFVS/RamNet.lean#L188-L191) · [proof](../DFVS/RamNet.lean#L192-L214) | [indexedflow L171](indexedflow.tex#L171), [indexedflow L179](indexedflow.tex#L179) |

## [14. An indexed program for the recursive split](indexedsplit.tex)

### [RamSccMachine](../DFVS/RamSccMachine.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamScc.Rows.mk`](../DFVS/RamSccMachine.lean#L24) | §14 |
| [`RamScc.Rows`](../DFVS/RamSccMachine.lean#L24-L31) | §14 |
| [`RamScc.Rows.casesOn`](../DFVS/RamSccMachine.lean#L24-L31) | §14 |
| [`RamScc.Rows.rec`](../DFVS/RamSccMachine.lean#L24-L31) | §14 |
| [`RamScc.Rows.recOn`](../DFVS/RamSccMachine.lean#L24-L31) | §14 |
| [`RamScc.Rows.all`](../DFVS/RamSccMachine.lean#L26) | §14 |
| [`RamScc.Rows.nodup`](../DFVS/RamSccMachine.lean#L27) | §14 |
| [`RamScc.Rows.fwd`](../DFVS/RamSccMachine.lean#L28) | §14 |
| [`RamScc.Rows.rev`](../DFVS/RamSccMachine.lean#L29) | §14 |
| [`RamScc.Rows.fwd_len`](../DFVS/RamSccMachine.lean#L30) | §14 |
| [`RamScc.Rows.rev_len`](../DFVS/RamSccMachine.lean#L31) | §14 |
| [`RamScc.Work.mk`](../DFVS/RamSccMachine.lean#L33) | §14 |
| [`RamScc.Work.mk.noConfusion`](../DFVS/RamSccMachine.lean#L33) | §14 |
| [`RamScc.Work`](../DFVS/RamSccMachine.lean#L33-L36) | §14 |
| [`RamScc.Work.casesOn`](../DFVS/RamSccMachine.lean#L33-L36) | §14 |
| [`RamScc.Work.noConfusion`](../DFVS/RamSccMachine.lean#L33-L36) | §14 |
| [`RamScc.Work.rec`](../DFVS/RamSccMachine.lean#L33-L36) | §14 |
| [`RamScc.Work.recOn`](../DFVS/RamSccMachine.lean#L33-L36) | §14 |
| [`RamScc.Work.mark`](../DFVS/RamSccMachine.lean#L34) | §14 |
| [`RamScc.Work.tag`](../DFVS/RamSccMachine.lean#L35) | §14 |
| [`RamScc.Work.out`](../DFVS/RamSccMachine.lean#L36) | §14 |
| [`RamScc.Config.mk`](../DFVS/RamSccMachine.lean#L38) | §14 |
| [`RamScc.Config.mk.noConfusion`](../DFVS/RamSccMachine.lean#L38) | §14 |
| [`RamScc.Config`](../DFVS/RamSccMachine.lean#L38-L42) | [indexedsplit L30](indexedsplit.tex#L30) |
| [`RamScc.Config.casesOn`](../DFVS/RamSccMachine.lean#L38-L42) | §14 |
| [`RamScc.Config.noConfusion`](../DFVS/RamSccMachine.lean#L38-L42) | §14 |
| [`RamScc.Config.rec`](../DFVS/RamSccMachine.lean#L38-L42) | §14 |
| [`RamScc.Config.recOn`](../DFVS/RamSccMachine.lean#L38-L42) | §14 |
| [`RamScc.Config.work`](../DFVS/RamSccMachine.lean#L39) | §14 |
| [`RamScc.Config.next`](../DFVS/RamSccMachine.lean#L40) | §14 |
| [`RamScc.Config.roots`](../DFVS/RamSccMachine.lean#L41) | §14 |
| [`RamScc.Config.stack`](../DFVS/RamSccMachine.lean#L42) | §14 |
| [`RamScc.blank`](../DFVS/RamSccMachine.lean#L44) | §14 |
| [`RamScc.start`](../DFVS/RamSccMachine.lean#L46) | §14 |
| [`RamScc.leave`](../DFVS/RamSccMachine.lean#L48) | §14 |
| [`RamScc.enter`](../DFVS/RamSccMachine.lean#L52-L53) | §14 |
| [`RamScc.test`](../DFVS/RamSccMachine.lean#L57-L59) | §14 |
| [`RamScc.step`](../DFVS/RamSccMachine.lean#L65-L69) | [indexedsplit L30](indexedsplit.tex#L30), [sccsim L49](sccsim.tex#L49) |
| [`RamScc.clock`](../DFVS/RamSccMachine.lean#L71-L73) | §14 |
| [`RamScc.clock_eq`](../DFVS/RamSccMachine.lean#L75-L79) · [statement](../DFVS/RamSccMachine.lean#L75-L76) · [proof](../DFVS/RamSccMachine.lean#L77-L79) | §14 |
| [`RamScc.pass`](../DFVS/RamSccMachine.lean#L81-L82) | [sccpass L19](sccpass.tex#L19) |
| [`RamScc.rank`](../DFVS/RamSccMachine.lean#L84-L87) | §14 |
| [`RamScc.reset`](../DFVS/RamSccMachine.lean#L90-L91) | §14 |
| [`RamScc.initializeBanks`](../DFVS/RamSccMachine.lean#L93-L94) | §14 |
| [`RamScc.reset_spec`](../DFVS/RamSccMachine.lean#L96-L109) (private) · [statement](../DFVS/RamSccMachine.lean#L96-L99) · [proof](../DFVS/RamSccMachine.lean#L100-L109) | §14 |
| [`RamScc.initializeBanks_eq`](../DFVS/RamSccMachine.lean#L111-L122) · [statement](../DFVS/RamSccMachine.lean#L111-L112) · [proof](../DFVS/RamSccMachine.lean#L113-L122) | §14 |
| [`RamScc.Work.seen`](../DFVS/RamSccMachine.lean#L126) | §14 |
| [`RamScc.mem_seen`](../DFVS/RamSccMachine.lean#L129-L131) · [statement](../DFVS/RamSccMachine.lean#L129-L130) · [proof](../DFVS/RamSccMachine.lean#L131) | §14 |
| [`RamScc.seen_enter`](../DFVS/RamSccMachine.lean#L133-L138) · [statement](../DFVS/RamSccMachine.lean#L133-L134) · [proof](../DFVS/RamSccMachine.lean#L135-L138) | §14 |
| [`RamScc.seen_leave`](../DFVS/RamSccMachine.lean#L141-L142) · [statement](../DFVS/RamSccMachine.lean#L141-L142) · [proof](../DFVS/RamSccMachine.lean#L142) | §14 |
| [`RamScc.seen_blank`](../DFVS/RamSccMachine.lean#L145-L147) · [statement](../DFVS/RamSccMachine.lean#L145) · [proof](../DFVS/RamSccMachine.lean#L146-L147) | §14 |
| [`RamScc.Bounded.mk`](../DFVS/RamSccMachine.lean#L151) | §14 |
| [`RamScc.Bounded`](../DFVS/RamSccMachine.lean#L151-L154) | [sccsim L46](sccsim.tex#L46) |
| [`RamScc.Bounded.casesOn`](../DFVS/RamSccMachine.lean#L151-L154) | §14 |
| [`RamScc.Bounded.rec`](../DFVS/RamSccMachine.lean#L151-L154) | §14 |
| [`RamScc.Bounded.recOn`](../DFVS/RamSccMachine.lean#L151-L154) | §14 |
| [`RamScc.Bounded.counter`](../DFVS/RamSccMachine.lean#L152) | §14 |
| [`RamScc.Bounded.cells`](../DFVS/RamSccMachine.lean#L153) | §14 |
| [`RamScc.Bounded.labels`](../DFVS/RamSccMachine.lean#L154) | §14 |
| [`RamScc.Bounded.test`](../DFVS/RamSccMachine.lean#L159-L177) · [statement](../DFVS/RamSccMachine.lean#L159-L160) · [proof](../DFVS/RamSccMachine.lean#L161-L177) | §14 |
| [`RamScc.Bounded.step`](../DFVS/RamSccMachine.lean#L179-L201) · [statement](../DFVS/RamSccMachine.lean#L179-L180) · [proof](../DFVS/RamSccMachine.lean#L181-L201) | [sccpass L42](sccpass.tex#L42) |
| [`RamScc.clock_bounds`](../DFVS/RamSccMachine.lean#L203-L213) · [statement](../DFVS/RamSccMachine.lean#L203-L207) · [proof](../DFVS/RamSccMachine.lean#L208-L213) | §14 |
| [`RamScc.Rows.length`](../DFVS/RamSccMachine.lean#L215-L217) · [statement](../DFVS/RamSccMachine.lean#L215) · [proof](../DFVS/RamSccMachine.lean#L216-L217) | §14 |

### [RamSccForest](../DFVS/RamSccForest.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamScc.Ordered`](../DFVS/RamSccForest.lean#L17-L21) | §14 |
| [`RamScc.Good.mk`](../DFVS/RamSccForest.lean#L25) | §14 |
| [`RamScc.Good`](../DFVS/RamSccForest.lean#L25-L27) | §14 |
| [`RamScc.Good.casesOn`](../DFVS/RamSccForest.lean#L25-L27) | §14 |
| [`RamScc.Good.rec`](../DFVS/RamSccForest.lean#L25-L27) | §14 |
| [`RamScc.Good.recOn`](../DFVS/RamSccForest.lean#L25-L27) | §14 |
| [`RamScc.Good.closed`](../DFVS/RamSccForest.lean#L26) | §14 |
| [`RamScc.Good.order`](../DFVS/RamSccForest.lean#L27) | §14 |
| [`RamScc.due`](../DFVS/RamSccForest.lean#L29) | §14 |
| [`RamScc.Segment.mk`](../DFVS/RamSccForest.lean#L32) | §14 |
| [`RamScc.Segment`](../DFVS/RamSccForest.lean#L32-L42) | §14 |
| [`RamScc.Segment.casesOn`](../DFVS/RamSccForest.lean#L32-L42) | §14 |
| [`RamScc.Segment.rec`](../DFVS/RamSccForest.lean#L32-L42) | §14 |
| [`RamScc.Segment.recOn`](../DFVS/RamSccForest.lean#L32-L42) | §14 |
| [`RamScc.Segment.good`](../DFVS/RamSccForest.lean#L34) | §14 |
| [`RamScc.Segment.grows`](../DFVS/RamSccForest.lean#L35) | §14 |
| [`RamScc.Segment.done`](../DFVS/RamSccForest.lean#L36) | §14 |
| [`RamScc.Segment.out`](../DFVS/RamSccForest.lean#L37) | §14 |
| [`RamScc.Segment.path`](../DFVS/RamSccForest.lean#L38) | §14 |
| [`RamScc.Segment.old`](../DFVS/RamSccForest.lean#L39) | §14 |
| [`RamScc.Segment.fresh`](../DFVS/RamSccForest.lean#L40) | §14 |
| [`RamScc.Segment.size`](../DFVS/RamSccForest.lean#L41) | §14 |
| [`RamScc.Segment.ticks`](../DFVS/RamSccForest.lean#L42) | §14 |
| [`RamScc.Segment.cons`](../DFVS/RamSccForest.lean#L44-L74) · [statement](../DFVS/RamSccForest.lean#L44-L45) · [proof](../DFVS/RamSccForest.lean#L46-L74) | §14 |
| [`RamScc.Segment.empty`](../DFVS/RamSccForest.lean#L76-L78) · [statement](../DFVS/RamSccForest.lean#L76) · [proof](../DFVS/RamSccForest.lean#L77-L78) | §14 |
| [`RamScc.Segment.skip`](../DFVS/RamSccForest.lean#L80-L82) · [statement](../DFVS/RamSccForest.lean#L80) · [proof](../DFVS/RamSccForest.lean#L81-L82) | §14 |
| [`RamScc.Segment.pop`](../DFVS/RamSccForest.lean#L88-L136) · [statement](../DFVS/RamSccForest.lean#L88-L91) · [proof](../DFVS/RamSccForest.lean#L92-L136) | [indexedsplit L93](indexedsplit.tex#L93) |
| [`RamScc.Calls`](../DFVS/RamSccForest.lean#L142-L146) | §14 |
| [`RamScc.Calls.row`](../DFVS/RamSccForest.lean#L148-L160) · [statement](../DFVS/RamSccForest.lean#L148-L152) · [proof](../DFVS/RamSccForest.lean#L153-L160) | [indexedsplit L76](indexedsplit.tex#L76) |
| [`RamScc.calls`](../DFVS/RamSccForest.lean#L162-L186) · [statement](../DFVS/RamSccForest.lean#L162) · [proof](../DFVS/RamSccForest.lean#L163-L186) | [indexedsplit L76](indexedsplit.tex#L76) |
| [`RamScc.Forest.mk`](../DFVS/RamSccForest.lean#L191) | §14 |
| [`RamScc.Forest`](../DFVS/RamSccForest.lean#L191-L199) | §14 |
| [`RamScc.Forest.casesOn`](../DFVS/RamSccForest.lean#L191-L199) | §14 |
| [`RamScc.Forest.rec`](../DFVS/RamSccForest.lean#L191-L199) | §14 |
| [`RamScc.Forest.recOn`](../DFVS/RamSccForest.lean#L191-L199) | §14 |
| [`RamScc.Forest.good`](../DFVS/RamSccForest.lean#L192) | §14 |
| [`RamScc.Forest.order`](../DFVS/RamSccForest.lean#L193) | §14 |
| [`RamScc.Forest.rest`](../DFVS/RamSccForest.lean#L194) | §14 |
| [`RamScc.Forest.full`](../DFVS/RamSccForest.lean#L195) | §14 |
| [`RamScc.Forest.size`](../DFVS/RamSccForest.lean#L196) | §14 |
| [`RamScc.Forest.small`](../DFVS/RamSccForest.lean#L197) | §14 |
| [`RamScc.Forest.edge`](../DFVS/RamSccForest.lean#L198) | §14 |
| [`RamScc.Forest.tied`](../DFVS/RamSccForest.lean#L199) | §14 |
| [`RamScc.Forest.back`](../DFVS/RamSccForest.lean#L204-L213) · [statement](../DFVS/RamSccForest.lean#L204-L205) · [proof](../DFVS/RamSccForest.lean#L206-L213) | §14 |
| [`RamScc.Forest.advance`](../DFVS/RamSccForest.lean#L216-L258) · [statement](../DFVS/RamSccForest.lean#L216-L217) · [proof](../DFVS/RamSccForest.lean#L218-L258) | [indexedsplit L99](indexedsplit.tex#L99) |
| [`RamScc.Forest.complete`](../DFVS/RamSccForest.lean#L262-L276) · [statement](../DFVS/RamSccForest.lean#L262-L265) · [proof](../DFVS/RamSccForest.lean#L266-L276) | §14 |
| [`RamScc.Finished.mk`](../DFVS/RamSccForest.lean#L280) | §14 |
| [`RamScc.Finished`](../DFVS/RamSccForest.lean#L280-L283) | §14 |
| [`RamScc.Finished.casesOn`](../DFVS/RamSccForest.lean#L280-L283) | §14 |
| [`RamScc.Finished.rec`](../DFVS/RamSccForest.lean#L280-L283) | §14 |
| [`RamScc.Finished.recOn`](../DFVS/RamSccForest.lean#L280-L283) | §14 |
| [`RamScc.Finished.idle`](../DFVS/RamSccForest.lean#L281) | §14 |
| [`RamScc.Finished.all`](../DFVS/RamSccForest.lean#L282) | §14 |
| [`RamScc.Finished.forest`](../DFVS/RamSccForest.lean#L283) | §14 |
| [`RamScc.pass_spec`](../DFVS/RamSccForest.lean#L287-L307) · [statement](../DFVS/RamSccForest.lean#L287-L289) · [proof](../DFVS/RamSccForest.lean#L290-L307) | [sccpass L58](sccpass.tex#L58) |

### [RamSccOrder](../DFVS/RamSccOrder.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamScc.Correct.mk`](../DFVS/RamSccOrder.lean#L12) | §14 |
| [`RamScc.Correct`](../DFVS/RamSccOrder.lean#L12-L15) | §14 |
| [`RamScc.Correct.casesOn`](../DFVS/RamSccOrder.lean#L12-L15) | §14 |
| [`RamScc.Correct.rec`](../DFVS/RamSccOrder.lean#L12-L15) | §14 |
| [`RamScc.Correct.recOn`](../DFVS/RamSccOrder.lean#L12-L15) | §14 |
| [`RamScc.Correct.small`](../DFVS/RamSccOrder.lean#L13) | §14 |
| [`RamScc.Correct.anti`](../DFVS/RamSccOrder.lean#L14) | §14 |
| [`RamScc.Correct.tied`](../DFVS/RamSccOrder.lean#L15) | §14 |
| [`RamScc.passes`](../DFVS/RamSccOrder.lean#L22-L32) · [statement](../DFVS/RamSccOrder.lean#L22-L26) · [proof](../DFVS/RamSccOrder.lean#L27-L32) | [pivot L48](pivot.tex#L48), [residualpass L33](residualpass.tex#L33) |
| [`RamScc.rank_spec`](../DFVS/RamSccOrder.lean#L34-L45) · [statement](../DFVS/RamSccOrder.lean#L34-L35) · [proof](../DFVS/RamSccOrder.lean#L36-L45) | [indexedsplit L52](indexedsplit.tex#L52), [indexedsplit L60](indexedsplit.tex#L60), [pivotscan L30](pivotscan.tex#L30) |
| [`RamScc.rankFrom`](../DFVS/RamSccOrder.lean#L50-L54) | §14 |
| [`RamScc.rankFrom_eq`](../DFVS/RamSccOrder.lean#L57-L60) · [statement](../DFVS/RamSccOrder.lean#L57-L58) · [proof](../DFVS/RamSccOrder.lean#L59-L60) | §14 |
| [`RamScc.initialized_spec`](../DFVS/RamSccOrder.lean#L65-L69) · [statement](../DFVS/RamSccOrder.lean#L65-L67) · [proof](../DFVS/RamSccOrder.lean#L68-L69) | §14 |
| [`RamScc.numbering`](../DFVS/RamSccOrder.lean#L72-L78) | §14 |

### [RamSccRows](../DFVS/RamSccRows.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamScc.Tables.mk`](../DFVS/RamSccRows.lean#L17) | §14 |
| [`RamScc.Tables.mk.noConfusion`](../DFVS/RamSccRows.lean#L17) | §14 |
| [`RamScc.Tables`](../DFVS/RamSccRows.lean#L17-L19) | §14 |
| [`RamScc.Tables.casesOn`](../DFVS/RamSccRows.lean#L17-L19) | §14 |
| [`RamScc.Tables.noConfusion`](../DFVS/RamSccRows.lean#L17-L19) | §14 |
| [`RamScc.Tables.rec`](../DFVS/RamSccRows.lean#L17-L19) | §14 |
| [`RamScc.Tables.recOn`](../DFVS/RamSccRows.lean#L17-L19) | §14 |
| [`RamScc.Tables.fwd`](../DFVS/RamSccRows.lean#L18) | §14 |
| [`RamScc.Tables.rev`](../DFVS/RamSccRows.lean#L19) | §14 |
| [`RamScc.empty`](../DFVS/RamSccRows.lean#L21) | §14 |
| [`RamScc.clear`](../DFVS/RamSccRows.lean#L25-L26) | §14 |
| [`RamScc.emit`](../DFVS/RamSccRows.lean#L28-L29) | [residualedges L14](residualedges.tex#L14), [residualrows L9](residualrows.tex#L9), [sccrows L19](sccrows.tex#L19) |
| [`RamScc.load`](../DFVS/RamSccRows.lean#L31-L36) | [indexedsplit L19](indexedsplit.tex#L19), [residualedges L24](residualedges.tex#L24) |
| [`RamScc.tables`](../DFVS/RamSccRows.lean#L38-L39) | [residual L35](residual.tex#L35), [residualedges L15](residualedges.tex#L15), [residualpass L15](residualpass.tex#L15) |
| [`RamScc.cleared`](../DFVS/RamSccRows.lean#L41-L50) (private) · [statement](../DFVS/RamSccRows.lean#L41-L43) · [proof](../DFVS/RamSccRows.lean#L44-L50) | §14 |
| [`RamScc.clear_eq`](../DFVS/RamSccRows.lean#L52-L60) · [statement](../DFVS/RamSccRows.lean#L52-L53) · [proof](../DFVS/RamSccRows.lean#L54-L60) | §14 |
| [`RamScc.Represents.mk`](../DFVS/RamSccRows.lean#L64) | §14 |
| [`RamScc.Represents`](../DFVS/RamSccRows.lean#L64-L68) | §14 |
| [`RamScc.Represents.casesOn`](../DFVS/RamSccRows.lean#L64-L68) | §14 |
| [`RamScc.Represents.rec`](../DFVS/RamSccRows.lean#L64-L68) | §14 |
| [`RamScc.Represents.recOn`](../DFVS/RamSccRows.lean#L64-L68) | §14 |
| [`RamScc.Represents.fwd`](../DFVS/RamSccRows.lean#L65) | §14 |
| [`RamScc.Represents.rev`](../DFVS/RamSccRows.lean#L66) | §14 |
| [`RamScc.Represents.fwd_len`](../DFVS/RamSccRows.lean#L67) | §14 |
| [`RamScc.Represents.rev_len`](../DFVS/RamSccRows.lean#L68) | §14 |
| [`RamScc.prepend_length`](../DFVS/RamSccRows.lean#L70-L79) (private) · [statement](../DFVS/RamSccRows.lean#L70-L71) · [proof](../DFVS/RamSccRows.lean#L72-L79) | §14 |
| [`RamScc.Represents.add`](../DFVS/RamSccRows.lean#L83-L99) (private) · [statement](../DFVS/RamSccRows.lean#L83-L84) · [proof](../DFVS/RamSccRows.lean#L85-L99) | §14 |
| [`RamScc.Represents.weaken`](../DFVS/RamSccRows.lean#L102-L103) (private) · [statement](../DFVS/RamSccRows.lean#L102) · [proof](../DFVS/RamSccRows.lean#L103) | §14 |
| [`RamScc.Represents.conditional`](../DFVS/RamSccRows.lean#L105-L111) (private) · [statement](../DFVS/RamSccRows.lean#L105-L108) · [proof](../DFVS/RamSccRows.lean#L109-L111) | §14 |
| [`RamScc.relation`](../DFVS/RamSccRows.lean#L113-L115) | §14 |
| [`RamScc.tables_spec`](../DFVS/RamSccRows.lean#L117-L134) · [statement](../DFVS/RamSccRows.lean#L117-L118) · [proof](../DFVS/RamSccRows.lean#L119-L134) | [indexedsplit L26](indexedsplit.tex#L26) |
| [`RamScc.residualRows`](../DFVS/RamSccRows.lean#L138-L146) · [statement](../DFVS/RamSccRows.lean#L138-L140) · [proof](../DFVS/RamSccRows.lean#L141-L146) | [residualpass L32](residualpass.tex#L32) |
| [`RamScc.residualNumbering`](../DFVS/RamSccRows.lean#L150-L154) | §14 |

### [RamScc](../DFVS/RamScc.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamScc.programFrom`](../DFVS/RamScc.lean#L17-L25) | [indexedsplit L19](indexedsplit.tex#L19) |
| [`RamScc.program`](../DFVS/RamScc.lean#L27-L28) | [residual L18](residual.tex#L18), [residualpass L21](residualpass.tex#L21) |
| [`RamScc.time_programFrom`](../DFVS/RamScc.lean#L30-L34) · [statement](../DFVS/RamScc.lean#L30-L32) · [proof](../DFVS/RamScc.lean#L33-L34) | [indexedsplit L106](indexedsplit.tex#L106), [netmedian L60](netmedian.tex#L60) |
| [`RamScc.programFrom_spec`](../DFVS/RamScc.lean#L38-L51) · [statement](../DFVS/RamScc.lean#L38-L42) · [proof](../DFVS/RamScc.lean#L43-L51) | [indexedsplit L52](indexedsplit.tex#L52), [indexedsplit L60](indexedsplit.tex#L60) |
| [`RamScc.program_spec`](../DFVS/RamScc.lean#L53-L58) · [statement](../DFVS/RamScc.lean#L53-L57) · [proof](../DFVS/RamScc.lean#L58) | [residualpass L46](residualpass.tex#L46) |

### [RamSccBounds](../DFVS/RamSccBounds.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamScc.Linked`](../DFVS/RamSccBounds.lean#L9-L10) | §14 |
| [`RamScc.Linked.test`](../DFVS/RamSccBounds.lean#L14-L22) · [statement](../DFVS/RamSccBounds.lean#L14) · [proof](../DFVS/RamSccBounds.lean#L15-L22) | §14 |
| [`RamScc.Linked.step`](../DFVS/RamSccBounds.lean#L24-L41) · [statement](../DFVS/RamSccBounds.lean#L24) · [proof](../DFVS/RamSccBounds.lean#L25-L41) | §14 |
| [`RamScc.clock_linked`](../DFVS/RamSccBounds.lean#L43-L48) · [statement](../DFVS/RamSccBounds.lean#L43-L44) · [proof](../DFVS/RamSccBounds.lean#L45-L48) | §14 |
| [`RamScc.Safe.mk`](../DFVS/RamSccBounds.lean#L52) | §14 |
| [`RamScc.Safe`](../DFVS/RamSccBounds.lean#L52-L57) | §14 |
| [`RamScc.Safe.casesOn`](../DFVS/RamSccBounds.lean#L52-L57) | §14 |
| [`RamScc.Safe.rec`](../DFVS/RamSccBounds.lean#L52-L57) | §14 |
| [`RamScc.Safe.recOn`](../DFVS/RamSccBounds.lean#L52-L57) | §14 |
| [`RamScc.Safe.roots`](../DFVS/RamSccBounds.lean#L53) | §14 |
| [`RamScc.Safe.increment`](../DFVS/RamSccBounds.lean#L54) | §14 |
| [`RamScc.Safe.stack`](../DFVS/RamSccBounds.lean#L55) | §14 |
| [`RamScc.Safe.label`](../DFVS/RamSccBounds.lean#L56) | §14 |
| [`RamScc.Safe.pointers`](../DFVS/RamSccBounds.lean#L57) | §14 |
| [`RamScc.safe`](../DFVS/RamSccBounds.lean#L61-L73) · [statement](../DFVS/RamSccBounds.lean#L61-L62) · [proof](../DFVS/RamSccBounds.lean#L63-L73) | §14 |
| [`RamScc.safe_passes`](../DFVS/RamSccBounds.lean#L75-L81) · [statement](../DFVS/RamSccBounds.lean#L75-L79) · [proof](../DFVS/RamSccBounds.lean#L80-L81) | [indexedsplit L110](indexedsplit.tex#L110), [indexedsplit L117](indexedsplit.tex#L117) |
| [`RamScc.table_prefix`](../DFVS/RamSccBounds.lean#L84-L89) · [statement](../DFVS/RamSccBounds.lean#L84-L87) · [proof](../DFVS/RamSccBounds.lean#L88-L89) | [indexedsplit L28](indexedsplit.tex#L28) |

### [RamGraphSearch](../DFVS/RamGraphSearch.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.walkWire`](../DFVS/RamGraphSearch.lean#L17-L21) | [indexedsplit L128](indexedsplit.tex#L128) |
| [`Indexed.Data.walkNet`](../DFVS/RamGraphSearch.lean#L23-L25) | §14 |
| [`Indexed.Data.live`](../DFVS/RamGraphSearch.lean#L27) | §14 |
| [`Indexed.Data.step_arc`](../DFVS/RamGraphSearch.lean#L29-L35) · [statement](../DFVS/RamGraphSearch.lean#L29-L30) · [proof](../DFVS/RamGraphSearch.lean#L31-L35) | [arrays L196](arrays.tex#L196) |
| [`Indexed.Data.arc_cases`](../DFVS/RamGraphSearch.lean#L37-L57) (private) · [statement](../DFVS/RamGraphSearch.lean#L37-L39) · [proof](../DFVS/RamGraphSearch.lean#L40-L57) | §14 |
| [`Indexed.Data.walk_orig`](../DFVS/RamGraphSearch.lean#L59-L69) · [statement](../DFVS/RamGraphSearch.lean#L59-L61) · [proof](../DFVS/RamGraphSearch.lean#L62-L69) | [arrays L196](arrays.tex#L196) |
| [`Indexed.Data.walk_src`](../DFVS/RamGraphSearch.lean#L71-L83) (private) · [statement](../DFVS/RamGraphSearch.lean#L71-L73) · [proof](../DFVS/RamGraphSearch.lean#L74-L83) | §14 |
| [`Indexed.Data.walk_iff`](../DFVS/RamGraphSearch.lean#L85-L104) · [statement](../DFVS/RamGraphSearch.lean#L85-L86) · [proof](../DFVS/RamGraphSearch.lean#L87-L104) | §14 |
| [`Indexed.Data.reach`](../DFVS/RamGraphSearch.lean#L110-L117) | §14 |
| [`Indexed.Data.labels`](../DFVS/RamGraphSearch.lean#L119-L125) | [netmedian L17](netmedian.tex#L17) |
| [`Indexed.Data.internalEdge`](../DFVS/RamGraphSearch.lean#L127-L128) | §14 |
| [`Indexed.Data.pivot`](../DFVS/RamGraphSearch.lean#L130-L132) | [indexedsplit L128](indexedsplit.tex#L128), [pivotscan L19](pivotscan.tex#L19) |
| [`Indexed.Data.time_reach`](../DFVS/RamGraphSearch.lean#L134-L140) · [statement](../DFVS/RamGraphSearch.lean#L134) · [proof](../DFVS/RamGraphSearch.lean#L135-L140) | [indexedsweep L87](indexedsweep.tex#L87) |
| [`Indexed.Data.time_labels`](../DFVS/RamGraphSearch.lean#L142-L149) · [statement](../DFVS/RamGraphSearch.lean#L142-L143) · [proof](../DFVS/RamGraphSearch.lean#L144-L149) | [arrays L212](arrays.tex#L212) |
| [`Indexed.Data.time_pivot`](../DFVS/RamGraphSearch.lean#L151-L155) · [statement](../DFVS/RamGraphSearch.lean#L151) · [proof](../DFVS/RamGraphSearch.lean#L152-L155) | [indexedsplit L137](indexedsplit.tex#L137), [indexedsplit L143](indexedsplit.tex#L143) |
| [`Indexed.Data.Valid.reach`](../DFVS/RamGraphSearch.lean#L158-L163) · [statement](../DFVS/RamGraphSearch.lean#L158-L159) · [proof](../DFVS/RamGraphSearch.lean#L160-L163) | [indexedsweep L87](indexedsweep.tex#L87) |
| [`Indexed.Data.Valid.labels`](../DFVS/RamGraphSearch.lean#L165-L169) · [statement](../DFVS/RamGraphSearch.lean#L165-L166) · [proof](../DFVS/RamGraphSearch.lean#L167-L169) | [netmedian L39](netmedian.tex#L39), [pivotscan L39](pivotscan.tex#L39) |
| [`Indexed.Data.pivot_fold`](../DFVS/RamGraphSearch.lean#L173-L178) (private) · [statement](../DFVS/RamGraphSearch.lean#L173-L175) · [proof](../DFVS/RamGraphSearch.lean#L176-L178) | §14 |
| [`Indexed.Data.forward`](../DFVS/RamGraphSearch.lean#L181-L185) (private) · [statement](../DFVS/RamGraphSearch.lean#L181-L182) · [proof](../DFVS/RamGraphSearch.lean#L183-L185) | §14 |
| [`Indexed.Data.closed`](../DFVS/RamGraphSearch.lean#L188-L194) · [statement](../DFVS/RamGraphSearch.lean#L188-L189) · [proof](../DFVS/RamGraphSearch.lean#L190-L194) | [arrays L208](arrays.tex#L208) |
| [`Indexed.Data.Valid.pivot`](../DFVS/RamGraphSearch.lean#L196-L226) · [statement](../DFVS/RamGraphSearch.lean#L196-L198) · [proof](../DFVS/RamGraphSearch.lean#L199-L226) | [indexedsplit L137](indexedsplit.tex#L137), [indexedsplit L143](indexedsplit.tex#L143), [regiontest L25](regiontest.tex#L25) |

### [RamMedianProgram](../DFVS/RamMedianProgram.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamMedian.entry`](../DFVS/RamMedianProgram.lean#L17-L19) | [medianread L39](medianread.tex#L39) |
| [`RamMedian.Bins`](../DFVS/RamMedianProgram.lean#L21) | §14 |
| [`RamMedian.clear`](../DFVS/RamMedianProgram.lean#L23) | §14 |
| [`RamMedian.add`](../DFVS/RamMedianProgram.lean#L25-L26) | [medianfill L56](medianfill.tex#L56) |
| [`RamMedian.arcTime`](../DFVS/RamMedianProgram.lean#L28) | §14 |
| [`RamMedian.fill`](../DFVS/RamMedianProgram.lean#L30-L33) | [medianfill L20](medianfill.tex#L20), [medianscan L17](medianscan.tex#L17) |
| [`RamMedian.Prefix`](../DFVS/RamMedianProgram.lean#L35) | §14 |
| [`RamMedian.advance`](../DFVS/RamMedianProgram.lean#L38-L40) | [medianscan L31](medianscan.tex#L31) |
| [`RamMedian.side`](../DFVS/RamMedianProgram.lean#L42) | §14 |
| [`RamMedian.pair`](../DFVS/RamMedianProgram.lean#L44-L47) | [medianpair L3](medianpair.tex#L3), [medianpair L11](medianpair.tex#L11), [medianscan L58](medianscan.tex#L58) |
| [`RamMedian.program`](../DFVS/RamMedianProgram.lean#L51-L62) | [netmedian L19](netmedian.tex#L19) |
| [`RamMedian.time_eq`](../DFVS/RamMedianProgram.lean#L64-L68) · [statement](../DFVS/RamMedianProgram.lean#L64-L65) · [proof](../DFVS/RamMedianProgram.lean#L66-L68) | [indexedsplit L168](indexedsplit.tex#L168), [indexedsplit L175](indexedsplit.tex#L175) |
| [`RamMedian.time_program`](../DFVS/RamMedianProgram.lean#L70-L73) · [statement](../DFVS/RamMedianProgram.lean#L70-L71) · [proof](../DFVS/RamMedianProgram.lean#L72-L73) | §14 |
| [`RamMedian.clear_eq`](../DFVS/RamMedianProgram.lean#L76-L81) · [statement](../DFVS/RamMedianProgram.lean#L76) · [proof](../DFVS/RamMedianProgram.lean#L77-L81) | §14 |
| [`RamMedian.events`](../DFVS/RamMedianProgram.lean#L84) | §14 |
| [`RamMedian.fill_eq`](../DFVS/RamMedianProgram.lean#L87-L90) · [statement](../DFVS/RamMedianProgram.lean#L87-L88) · [proof](../DFVS/RamMedianProgram.lean#L89-L90) | [indexedsplit L201](indexedsplit.tex#L201), [medianfill L59](medianfill.tex#L59) |
| [`RamMedian.bin_count`](../DFVS/RamMedianProgram.lean#L94-L102) · [statement](../DFVS/RamMedianProgram.lean#L94-L95) · [proof](../DFVS/RamMedianProgram.lean#L96-L102) | [medianfill L51](medianfill.tex#L51) |
| [`RamMedian.scan_eq`](../DFVS/RamMedianProgram.lean#L104-L112) · [statement](../DFVS/RamMedianProgram.lean#L104-L106) · [proof](../DFVS/RamMedianProgram.lean#L107-L112) | [indexedsplit L210](indexedsplit.tex#L210), [medianscan L51](medianscan.tex#L51) |
| [`RamMedian.counter_bounds`](../DFVS/RamMedianProgram.lean#L117-L124) · [statement](../DFVS/RamMedianProgram.lean#L117-L119) · [proof](../DFVS/RamMedianProgram.lean#L120-L124) | §14 |
| [`RamMedian.events_count`](../DFVS/RamMedianProgram.lean#L129-L157) · [statement](../DFVS/RamMedianProgram.lean#L129-L131) · [proof](../DFVS/RamMedianProgram.lean#L132-L157) | [indexedsplit L207](indexedsplit.tex#L207) |
| [`RamMedian.total_mass`](../DFVS/RamMedianProgram.lean#L159-L164) · [statement](../DFVS/RamMedianProgram.lean#L159) · [proof](../DFVS/RamMedianProgram.lean#L160-L164) | §14 |
| [`RamMedian.program_value`](../DFVS/RamMedianProgram.lean#L166-L176) · [statement](../DFVS/RamMedianProgram.lean#L166-L170) · [proof](../DFVS/RamMedianProgram.lean#L171-L176) | §14 |

### [RamMedianOrder](../DFVS/RamMedianOrder.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamMedian.net`](../DFVS/RamMedianOrder.lean#L10-L11) | §14 |
| [`RamMedian.classicalEq`](../DFVS/RamMedianOrder.lean#L13-L14) (private) | §14 |
| [`RamMedian.net_eq`](../DFVS/RamMedianOrder.lean#L16-L19) · [statement](../DFVS/RamMedianOrder.lean#L16-L17) · [proof](../DFVS/RamMedianOrder.lean#L18-L19) | §14 |
| [`RamMedian.allowed_eq`](../DFVS/RamMedianOrder.lean#L21-L26) · [statement](../DFVS/RamMedianOrder.lean#L21-L22) · [proof](../DFVS/RamMedianOrder.lean#L23-L26) | §14 |
| [`RamMedian.encoded_side`](../DFVS/RamMedianOrder.lean#L28-L33) (private) · [statement](../DFVS/RamMedianOrder.lean#L28-L30) · [proof](../DFVS/RamMedianOrder.lean#L31-L33) | §14 |
| [`RamMedian.Chain.mk`](../DFVS/RamMedianOrder.lean#L35) | §14 |
| [`RamMedian.Chain`](../DFVS/RamMedianOrder.lean#L35-L42) | §14 |
| [`RamMedian.Chain.casesOn`](../DFVS/RamMedianOrder.lean#L35-L42) | §14 |
| [`RamMedian.Chain.rec`](../DFVS/RamMedianOrder.lean#L35-L42) | §14 |
| [`RamMedian.Chain.recOn`](../DFVS/RamMedianOrder.lean#L35-L42) | §14 |
| [`RamMedian.Chain.opt`](../DFVS/RamMedianOrder.lean#L37) | §14 |
| [`RamMedian.Chain.ordered`](../DFVS/RamMedianOrder.lean#L38) | §14 |
| [`RamMedian.Chain.extreme`](../DFVS/RamMedianOrder.lean#L39) | §14 |
| [`RamMedian.Chain.adj`](../DFVS/RamMedianOrder.lean#L41) | §14 |
| [`RamMedian.lower`](../DFVS/RamMedianOrder.lean#L46-L49) · [statement](../DFVS/RamMedianOrder.lean#L46-L47) · [proof](../DFVS/RamMedianOrder.lean#L48-L49) | §14 |
| [`RamMedian.chain`](../DFVS/RamMedianOrder.lean#L51-L83) · [statement](../DFVS/RamMedianOrder.lean#L51-L54) · [proof](../DFVS/RamMedianOrder.lean#L55-L83) | §14 |

### [RamMedian](../DFVS/RamMedian.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamMedian.entry_spec`](../DFVS/RamMedian.lean#L17-L27) · [statement](../DFVS/RamMedian.lean#L17-L22) · [proof](../DFVS/RamMedian.lean#L23-L27) | [indexedsplit L196](indexedsplit.tex#L196) |
| [`RamMedian.entry_le`](../DFVS/RamMedian.lean#L30-L35) · [statement](../DFVS/RamMedian.lean#L30-L32) · [proof](../DFVS/RamMedian.lean#L33-L35) | §14 |
| [`RamMedian.pair_spec`](../DFVS/RamMedian.lean#L37-L75) · [statement](../DFVS/RamMedian.lean#L37-L43) · [proof](../DFVS/RamMedian.lean#L44-L75) | §14 |
| [`RamMedian.program_of_eq`](../DFVS/RamMedian.lean#L79-L95) · [statement](../DFVS/RamMedian.lean#L79-L89) · [proof](../DFVS/RamMedian.lean#L90-L95) | §14 |
| [`RamMedian.root`](../DFVS/RamMedian.lean#L97-L99) | §14 |
| [`RamMedian.program_spec`](../DFVS/RamMedian.lean#L101-L111) · [statement](../DFVS/RamMedian.lean#L101-L110) · [proof](../DFVS/RamMedian.lean#L111) | [indexedsplit L168](indexedsplit.tex#L168), [indexedsplit L175](indexedsplit.tex#L175) |

### [RamMedianBounds](../DFVS/RamMedianBounds.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamMedian.outside_bin`](../DFVS/RamMedianBounds.lean#L7-L15) · [statement](../DFVS/RamMedianBounds.lean#L7-L8) · [proof](../DFVS/RamMedianBounds.lean#L9-L15) | §14 |
| [`RamMedian.partial_bin`](../DFVS/RamMedianBounds.lean#L21-L30) · [statement](../DFVS/RamMedianBounds.lean#L21-L22) · [proof](../DFVS/RamMedianBounds.lean#L23-L30) | [indexedsplit L222](indexedsplit.tex#L222), [indexedsplit L229](indexedsplit.tex#L229) |
| [`RamMedian.prefix_bounds`](../DFVS/RamMedianBounds.lean#L32-L61) · [statement](../DFVS/RamMedianBounds.lean#L32-L36) · [proof](../DFVS/RamMedianBounds.lean#L37-L61) | [indexedsplit L222](indexedsplit.tex#L222), [indexedsplit L229](indexedsplit.tex#L229), [medianscan L46](medianscan.tex#L46) |
| [`RamMedian.event_bounds`](../DFVS/RamMedianBounds.lean#L65-L75) · [statement](../DFVS/RamMedianBounds.lean#L65-L69) · [proof](../DFVS/RamMedianBounds.lean#L70-L75) | [indexedsplit L231](indexedsplit.tex#L231) |

### [RamDivision](../DFVS/RamDivision.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Division.mk`](../DFVS/RamDivision.lean#L6) | §14 |
| [`Indexed.Division.mk.noConfusion`](../DFVS/RamDivision.lean#L6) | §14 |
| [`Indexed.Division`](../DFVS/RamDivision.lean#L6-L10) | §14 |
| [`Indexed.Division.casesOn`](../DFVS/RamDivision.lean#L6-L10) | §14 |
| [`Indexed.Division.noConfusion`](../DFVS/RamDivision.lean#L6-L10) | §14 |
| [`Indexed.Division.rec`](../DFVS/RamDivision.lean#L6-L10) | §14 |
| [`Indexed.Division.recOn`](../DFVS/RamDivision.lean#L6-L10) | §14 |
| [`Indexed.Division.S`](../DFVS/RamDivision.lean#L7) | §14 |
| [`Indexed.Division.A`](../DFVS/RamDivision.lean#L8) | §14 |
| [`Indexed.Division.B`](../DFVS/RamDivision.lean#L9) | §14 |
| [`Indexed.Division.budget`](../DFVS/RamDivision.lean#L10) | §14 |
| [`Indexed.Division.plan`](../DFVS/RamDivision.lean#L12-L14) | §14 |

### [RamDivideRoot](../DFVS/RamDivideRoot.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.AtRoot`](../DFVS/RamDivideRoot.lean#L13-L20) | §14 |
| [`Indexed.Data.rootPair`](../DFVS/RamDivideRoot.lean#L25-L36) | [indexedsplit L242](indexedsplit.tex#L242), [regionrounds L5](regionrounds.tex#L5), [rootquery L18](rootquery.tex#L18), [rounds L7](rounds.tex#L7) |
| [`Indexed.Data.rootPair_time`](../DFVS/RamDivideRoot.lean#L38-L58) · [statement](../DFVS/RamDivideRoot.lean#L38-L39) · [proof](../DFVS/RamDivideRoot.lean#L40-L58) | [indexedsplit L309](indexedsplit.tex#L309) |
| [`Indexed.Data.failed`](../DFVS/RamDivideRoot.lean#L60-L70) (private) · [statement](../DFVS/RamDivideRoot.lean#L60-L62) · [proof](../DFVS/RamDivideRoot.lean#L63-L70) | §14 |
| [`Indexed.Data.fail_post`](../DFVS/RamDivideRoot.lean#L72-L77) (private) · [statement](../DFVS/RamDivideRoot.lean#L72-L74) · [proof](../DFVS/RamDivideRoot.lean#L75-L77) | §14 |
| [`Indexed.Data.pair_post`](../DFVS/RamDivideRoot.lean#L79-L89) (private) · [statement](../DFVS/RamDivideRoot.lean#L79-L83) · [proof](../DFVS/RamDivideRoot.lean#L84-L89) | §14 |
| [`Indexed.Data.Valid.rootPair`](../DFVS/RamDivideRoot.lean#L91-L112) · [statement](../DFVS/RamDivideRoot.lean#L91-L92) · [proof](../DFVS/RamDivideRoot.lean#L93-L112) | [indexedsplit L249](indexedsplit.tex#L249), [rootquery L42](rootquery.tex#L42) |

### [RamDivideRegion](../DFVS/RamDivideRegion.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.outside_iff`](../DFVS/RamDivideRegion.lean#L15-L27) · [statement](../DFVS/RamDivideRegion.lean#L15-L16) · [proof](../DFVS/RamDivideRegion.lean#L17-L27) | §14 |
| [`Indexed.Data.acyclicRegion`](../DFVS/RamDivideRegion.lean#L32-L35) | [regiontest L7](regiontest.tex#L7), [regiontest L16](regiontest.tex#L16) |
| [`Indexed.Data.Valid.acyclicRegion`](../DFVS/RamDivideRegion.lean#L37-L41) · [statement](../DFVS/RamDivideRegion.lean#L37-L38) · [proof](../DFVS/RamDivideRegion.lean#L39-L41) | [regiontest L23](regiontest.tex#L23) |
| [`Indexed.Data.time_acyclicRegion`](../DFVS/RamDivideRegion.lean#L43-L48) · [statement](../DFVS/RamDivideRegion.lean#L43-L44) · [proof](../DFVS/RamDivideRegion.lean#L45-L48) | §14 |
| [`Indexed.Data.finishRegion`](../DFVS/RamDivideRegion.lean#L50-L52) | [regions L80](regions.tex#L80) |
| [`Indexed.Data.Valid.finishRegion`](../DFVS/RamDivideRegion.lean#L55-L62) · [statement](../DFVS/RamDivideRegion.lean#L55-L58) · [proof](../DFVS/RamDivideRegion.lean#L59-L62) | §14 |
| [`Indexed.Data.time_finishRegion`](../DFVS/RamDivideRegion.lean#L64-L69) · [statement](../DFVS/RamDivideRegion.lean#L64-L65) · [proof](../DFVS/RamDivideRegion.lean#L66-L69) | §14 |
| [`Indexed.Data.regions`](../DFVS/RamDivideRegion.lean#L71-L86) | [indexedsplit L242](indexedsplit.tex#L242), [regionbanks L48](regionbanks.tex#L48), [regions L4](regions.tex#L4), [rounds L7](rounds.tex#L7) |
| [`Indexed.Data.time_regions`](../DFVS/RamDivideRegion.lean#L88-L103) · [statement](../DFVS/RamDivideRegion.lean#L88-L89) · [proof](../DFVS/RamDivideRegion.lean#L90-L103) | [indexedsplit L252](indexedsplit.tex#L252), [indexedsplit L259](indexedsplit.tex#L259) |
| [`Indexed.Data.Valid.regions`](../DFVS/RamDivideRegion.lean#L105-L140) · [statement](../DFVS/RamDivideRegion.lean#L105-L109) · [proof](../DFVS/RamDivideRegion.lean#L110-L140) | [indexedsplit L252](indexedsplit.tex#L252), [indexedsplit L259](indexedsplit.tex#L259) |

### [RamDivide](../DFVS/RamDivide.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.continue_round`](../DFVS/RamDivide.lean#L21-L49) (private) · [statement](../DFVS/RamDivide.lean#L21-L28) · [proof](../DFVS/RamDivide.lean#L29-L49) | §14 |
| [`Indexed.Data.smaller`](../DFVS/RamDivide.lean#L56) | §14 |
| [`Indexed.Data.rounds`](../DFVS/RamDivide.lean#L58-L68) | [rounds L14](rounds.tex#L14) |
| [`Indexed.Data.smaller_plan`](../DFVS/RamDivide.lean#L71-L75) · [statement](../DFVS/RamDivide.lean#L71-L72) · [proof](../DFVS/RamDivide.lean#L73-L75) | §14 |
| [`Indexed.Data.Valid.rounds`](../DFVS/RamDivide.lean#L77-L111) · [statement](../DFVS/RamDivide.lean#L77-L79) · [proof](../DFVS/RamDivide.lean#L80-L111) | §14 |
| [`Indexed.Data.rounds_time`](../DFVS/RamDivide.lean#L113-L135) · [statement](../DFVS/RamDivide.lean#L113-L114) · [proof](../DFVS/RamDivide.lean#L115-L135) | [indexedsplit L311](indexedsplit.tex#L311) |
| [`Indexed.Data.split`](../DFVS/RamDivide.lean#L139-L150) | [indexedsplit L286](indexedsplit.tex#L286) |
| [`Indexed.Data.empty_good`](../DFVS/RamDivide.lean#L153-L162) (private) · [statement](../DFVS/RamDivide.lean#L153-L154) · [proof](../DFVS/RamDivide.lean#L155-L162) | §14 |
| [`Indexed.Data.Valid.split_spec`](../DFVS/RamDivide.lean#L164-L192) · [statement](../DFVS/RamDivide.lean#L164-L166) · [proof](../DFVS/RamDivide.lean#L167-L192) | [indexedsplit L285](indexedsplit.tex#L285), [indexedsplit L291](indexedsplit.tex#L291) |
| [`Indexed.Data.Valid.split_time`](../DFVS/RamDivide.lean#L194-L214) · [statement](../DFVS/RamDivide.lean#L194-L195) · [proof](../DFVS/RamDivide.lean#L196-L214) | [indexedsplit L285](indexedsplit.tex#L285), [indexedsplit L291](indexedsplit.tex#L291) |

### [RamDivideBounds](../DFVS/RamDivideBounds.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.dimensions`](../DFVS/RamDivideBounds.lean#L20-L34) · [statement](../DFVS/RamDivideBounds.lean#L20-L24) · [proof](../DFVS/RamDivideBounds.lean#L25-L34) | [indexedsplit L317](indexedsplit.tex#L317), [indexedsplit L324](indexedsplit.tex#L324) |
| [`Indexed.Data.Active`](../DFVS/RamDivideBounds.lean#L39-L45) | §14 |
| [`Indexed.Data.Active.casesOn`](../DFVS/RamDivideBounds.lean#L39-L45) | §14 |
| [`Indexed.Data.Active.rec`](../DFVS/RamDivideBounds.lean#L39-L45) | §14 |
| [`Indexed.Data.Active.recOn`](../DFVS/RamDivideBounds.lean#L39-L45) | §14 |
| [`Indexed.Data.Active.first`](../DFVS/RamDivideBounds.lean#L40-L41) | §14 |
| [`Indexed.Data.Active.retry`](../DFVS/RamDivideBounds.lean#L42-L45) | §14 |
| [`Indexed.Data.Active.counter`](../DFVS/RamDivideBounds.lean#L47-L50) · [statement](../DFVS/RamDivideBounds.lean#L47) · [proof](../DFVS/RamDivideBounds.lean#L48-L50) | §14 |
| [`Indexed.Data.Active.tables`](../DFVS/RamDivideBounds.lean#L54-L83) · [statement](../DFVS/RamDivideBounds.lean#L54-L62) · [proof](../DFVS/RamDivideBounds.lean#L63-L83) | [indexedsplit L317](indexedsplit.tex#L317), [indexedsplit L324](indexedsplit.tex#L324) |
| [`Indexed.Data.split_budget`](../DFVS/RamDivideBounds.lean#L85-L89) · [statement](../DFVS/RamDivideBounds.lean#L85-L86) · [proof](../DFVS/RamDivideBounds.lean#L87-L89) | [indexedsplit L330](indexedsplit.tex#L330) |

## [15. Generating the branches in order](indexedticket.tex)

### [RamTicketCode](../DFVS/RamTicketCode.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.binom`](../DFVS/RamTicketCode.lean#L22-L26) | §15 |
| [`RamTicket.binom_eq`](../DFVS/RamTicketCode.lean#L28-L33) · [statement](../DFVS/RamTicketCode.lean#L28) · [proof](../DFVS/RamTicketCode.lean#L29-L33) | §15 |
| [`RamTicket.binom_numerator`](../DFVS/RamTicketCode.lean#L35-L38) · [statement](../DFVS/RamTicketCode.lean#L35) · [proof](../DFVS/RamTicketCode.lean#L36-L38) | §15 |
| [`RamTicket.radixOptions`](../DFVS/RamTicketCode.lean#L40-L42) | §15 |
| [`RamTicket.radixOptions_eq`](../DFVS/RamTicketCode.lean#L44-L45) · [statement](../DFVS/RamTicketCode.lean#L44) · [proof](../DFVS/RamTicketCode.lean#L45) | §15 |
| [`RamTicket.Index.mk`](../DFVS/RamTicketCode.lean#L47) | §15 |
| [`RamTicket.Index.mk.noConfusion`](../DFVS/RamTicketCode.lean#L47) | §15 |
| [`RamTicket.Index`](../DFVS/RamTicketCode.lean#L47-L53) | [indexedticket L133](indexedticket.tex#L133) |
| [`RamTicket.Index.casesOn`](../DFVS/RamTicketCode.lean#L47-L53) | §15 |
| [`RamTicket.Index.noConfusion`](../DFVS/RamTicketCode.lean#L47-L53) | §15 |
| [`RamTicket.Index.rec`](../DFVS/RamTicketCode.lean#L47-L53) | §15 |
| [`RamTicket.Index.recOn`](../DFVS/RamTicketCode.lean#L47-L53) | §15 |
| [`RamTicket.Index.limit`](../DFVS/RamTicketCode.lean#L48) | §15 |
| [`RamTicket.Index.decode`](../DFVS/RamTicketCode.lean#L49) | §15 |
| [`RamTicket.Index.nodes`](../DFVS/RamTicketCode.lean#L50) | §15 |
| [`RamTicket.Index.setup`](../DFVS/RamTicketCode.lean#L51) | §15 |
| [`RamTicket.Index.bij`](../DFVS/RamTicketCode.lean#L52) | §15 |
| [`RamTicket.Index.charge`](../DFVS/RamTicketCode.lean#L53) | §15 |
| [`RamTicket.Index.limit_eq`](../DFVS/RamTicketCode.lean#L58-L59) · [statement](../DFVS/RamTicketCode.lean#L58) · [proof](../DFVS/RamTicketCode.lean#L59) | §15 |
| [`RamTicket.Index.digit`](../DFVS/RamTicketCode.lean#L61-L67) | §15 |
| [`RamTicket.Index.prepared`](../DFVS/RamTicketCode.lean#L71-L77) | §15 |
| [`RamTicket.Index.change`](../DFVS/RamTicketCode.lean#L79-L87) | §15 |
| [`RamTicket.Index.pair`](../DFVS/RamTicketCode.lean#L89-L101) | §15 |
| [`RamTicket.Index.Table`](../DFVS/RamTicketCode.lean#L107) | §15 |
| [`RamTicket.Index.nilTable`](../DFVS/RamTicketCode.lean#L109-L118) | §15 |
| [`RamTicket.Index.addCell`](../DFVS/RamTicketCode.lean#L120-L137) | [indexedticket L146](indexedticket.tex#L146), [indexedticket L252](indexedticket.tex#L252) |
| [`RamTicket.Index.cells`](../DFVS/RamTicketCode.lean#L139-L144) | §15 |
| [`RamTicket.Index.cells_bound`](../DFVS/RamTicketCode.lean#L146-L154) (private) · [statement](../DFVS/RamTicketCode.lean#L146-L147) · [proof](../DFVS/RamTicketCode.lean#L148-L154) | §15 |
| [`RamTicket.Index.cells_setup`](../DFVS/RamTicketCode.lean#L156-L164) (private) · [statement](../DFVS/RamTicketCode.lean#L156-L157) · [proof](../DFVS/RamTicketCode.lean#L158-L164) | §15 |
| [`RamTicket.Index.allCells`](../DFVS/RamTicketCode.lean#L166-L170) | §15 |
| [`RamTicket.Index.table`](../DFVS/RamTicketCode.lean#L174-L176) | §15 |
| [`RamTicket.Index.table_bound`](../DFVS/RamTicketCode.lean#L178-L182) · [statement](../DFVS/RamTicketCode.lean#L178-L179) · [proof](../DFVS/RamTicketCode.lean#L180-L182) | §15 |
| [`RamTicket.Index.table_setup`](../DFVS/RamTicketCode.lean#L184-L188) · [statement](../DFVS/RamTicketCode.lean#L184-L185) · [proof](../DFVS/RamTicketCode.lean#L186-L188) | §15 |
| [`RamTicket.masks`](../DFVS/RamTicketCode.lean#L195-L197) | §15 |
| [`RamTicket.cuts`](../DFVS/RamTicketCode.lean#L199-L200) | §15 |
| [`RamTicket.options`](../DFVS/RamTicketCode.lean#L202-L204) | §15 |
| [`RamTicket.split`](../DFVS/RamTicketCode.lean#L206-L208) | §15 |
| [`RamTicket.plan`](../DFVS/RamTicketCode.lean#L210-L211) | §15 |
| [`RamTicket.ticket`](../DFVS/RamTicketCode.lean#L214) | [indexedticket L133](indexedticket.tex#L133) |
| [`RamTicket.ticket_limit`](../DFVS/RamTicketCode.lean#L216-L217) · [statement](../DFVS/RamTicketCode.lean#L216) · [proof](../DFVS/RamTicketCode.lean#L217) | [indexedticket L168](indexedticket.tex#L168) |
| [`RamTicket.ticket_bound`](../DFVS/RamTicketCode.lean#L219-L222) · [statement](../DFVS/RamTicketCode.lean#L219-L220) · [proof](../DFVS/RamTicketCode.lean#L221-L222) | §15 |
| [`RamTicket.level_bound`](../DFVS/RamTicketCode.lean#L224-L225) · [statement](../DFVS/RamTicketCode.lean#L224) · [proof](../DFVS/RamTicketCode.lean#L225) | §15 |
| [`RamTicket.period_bound`](../DFVS/RamTicketCode.lean#L229-L236) · [statement](../DFVS/RamTicketCode.lean#L229) · [proof](../DFVS/RamTicketCode.lean#L230-L236) | §15 |
| [`RamTicket.mask_size`](../DFVS/RamTicketCode.lean#L238-L240) · [statement](../DFVS/RamTicketCode.lean#L238) · [proof](../DFVS/RamTicketCode.lean#L239-L240) | §15 |
| [`RamTicket.size_bound`](../DFVS/RamTicketCode.lean#L242-L244) · [statement](../DFVS/RamTicketCode.lean#L242) · [proof](../DFVS/RamTicketCode.lean#L243-L244) | §15 |
| [`RamTicket.budget_bound`](../DFVS/RamTicketCode.lean#L246-L248) · [statement](../DFVS/RamTicketCode.lean#L246) · [proof](../DFVS/RamTicketCode.lean#L247-L248) | §15 |
| [`RamTicket.width_bound`](../DFVS/RamTicketCode.lean#L250-L251) · [statement](../DFVS/RamTicketCode.lean#L250) · [proof](../DFVS/RamTicketCode.lean#L251) | §15 |
| [`RamTicket.options_bound`](../DFVS/RamTicketCode.lean#L253-L260) · [statement](../DFVS/RamTicketCode.lean#L253-L254) · [proof](../DFVS/RamTicketCode.lean#L255-L260) | §15 |
| [`RamTicket.starts_bound`](../DFVS/RamTicketCode.lean#L262-L264) (private) · [statement](../DFVS/RamTicketCode.lean#L262) · [proof](../DFVS/RamTicketCode.lean#L263-L264) | §15 |
| [`RamTicket.split_nodes`](../DFVS/RamTicketCode.lean#L266-L273) · [statement](../DFVS/RamTicketCode.lean#L266-L267) · [proof](../DFVS/RamTicketCode.lean#L268-L273) | §15 |
| [`RamTicket.plan_nodes`](../DFVS/RamTicketCode.lean#L275-L282) · [statement](../DFVS/RamTicketCode.lean#L275-L276) · [proof](../DFVS/RamTicketCode.lean#L277-L282) | §15 |
| [`RamTicket.masks_nodes`](../DFVS/RamTicketCode.lean#L284-L287) · [statement](../DFVS/RamTicketCode.lean#L284) · [proof](../DFVS/RamTicketCode.lean#L285-L287) | §15 |
| [`RamTicket.cuts_nodes`](../DFVS/RamTicketCode.lean#L289-L292) · [statement](../DFVS/RamTicketCode.lean#L289) · [proof](../DFVS/RamTicketCode.lean#L290-L292) | §15 |
| [`RamTicket.ticket_nodes`](../DFVS/RamTicketCode.lean#L295-L301) · [statement](../DFVS/RamTicketCode.lean#L295) · [proof](../DFVS/RamTicketCode.lean#L296-L301) | [indexedticket L202](indexedticket.tex#L202) |
| [`RamTicket.split_setup`](../DFVS/RamTicketCode.lean#L303-L310) · [statement](../DFVS/RamTicketCode.lean#L303-L304) · [proof](../DFVS/RamTicketCode.lean#L305-L310) | §15 |
| [`RamTicket.plan_setup`](../DFVS/RamTicketCode.lean#L312-L319) · [statement](../DFVS/RamTicketCode.lean#L312-L313) · [proof](../DFVS/RamTicketCode.lean#L314-L319) | §15 |
| [`RamTicket.masks_setup`](../DFVS/RamTicketCode.lean#L321-L327) · [statement](../DFVS/RamTicketCode.lean#L321) · [proof](../DFVS/RamTicketCode.lean#L322-L327) | §15 |
| [`RamTicket.cuts_setup`](../DFVS/RamTicketCode.lean#L329-L332) · [statement](../DFVS/RamTicketCode.lean#L329) · [proof](../DFVS/RamTicketCode.lean#L330-L332) | §15 |
| [`RamTicket.ticket_setup`](../DFVS/RamTicketCode.lean#L335-L341) · [statement](../DFVS/RamTicketCode.lean#L335) · [proof](../DFVS/RamTicketCode.lean#L336-L341) | [indexedticket L201](indexedticket.tex#L201) |
| [`RamTicket.ticket_nodes_exp`](../DFVS/RamTicketCode.lean#L343-L347) · [statement](../DFVS/RamTicketCode.lean#L343) · [proof](../DFVS/RamTicketCode.lean#L344-L347) | §15 |

### [RamTicketProfile](../DFVS/RamTicketProfile.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.bump`](../DFVS/RamTicketProfile.lean#L15-L17) | §15 |
| [`RamTicket.unpack`](../DFVS/RamTicketProfile.lean#L21-L25) | §15 |
| [`RamTicket.unpack_cost`](../DFVS/RamTicketProfile.lean#L27-L30) · [statement](../DFVS/RamTicketProfile.lean#L27) · [proof](../DFVS/RamTicketProfile.lean#L28-L30) | §15 |
| [`RamTicket.unpack_length`](../DFVS/RamTicketProfile.lean#L32-L39) · [statement](../DFVS/RamTicketProfile.lean#L32) · [proof](../DFVS/RamTicketProfile.lean#L33-L39) | §15 |
| [`RamTicket.digits`](../DFVS/RamTicketProfile.lean#L41-L43) | §15 |
| [`RamTicket.pack`](../DFVS/RamTicketProfile.lean#L45-L47) | §15 |
| [`RamTicket.pack_bound`](../DFVS/RamTicketProfile.lean#L49-L54) · [statement](../DFVS/RamTicketProfile.lean#L49) · [proof](../DFVS/RamTicketProfile.lean#L50-L54) | §15 |
| [`RamTicket.pack_bump`](../DFVS/RamTicketProfile.lean#L56-L59) (private) · [statement](../DFVS/RamTicketProfile.lean#L56) · [proof](../DFVS/RamTicketProfile.lean#L57-L59) | §15 |
| [`RamTicket.pack_unpack`](../DFVS/RamTicketProfile.lean#L61-L74) · [statement](../DFVS/RamTicketProfile.lean#L61) · [proof](../DFVS/RamTicketProfile.lean#L62-L74) | [indexedticket L54](indexedticket.tex#L54) |
| [`RamTicket.unpack_pack`](../DFVS/RamTicketProfile.lean#L76-L99) · [statement](../DFVS/RamTicketProfile.lean#L76-L77) · [proof](../DFVS/RamTicketProfile.lean#L78-L99) | [indexedticket L53](indexedticket.tex#L53) |
| [`RamTicket.sample`](../DFVS/RamTicketProfile.lean#L101-L102) (private) | §15 |
| [`RamTicket.read`](../DFVS/RamTicketProfile.lean#L104-L105) | §15 |
| [`RamTicket.sample_length`](../DFVS/RamTicketProfile.lean#L107-L108) (private) · [statement](../DFVS/RamTicketProfile.lean#L107) · [proof](../DFVS/RamTicketProfile.lean#L108) | §15 |
| [`RamTicket.read_sample`](../DFVS/RamTicketProfile.lean#L110-L121) (private) · [statement](../DFVS/RamTicketProfile.lean#L110-L112) · [proof](../DFVS/RamTicketProfile.lean#L113-L121) | §15 |
| [`RamTicket.sample_read`](../DFVS/RamTicketProfile.lean#L123-L128) (private) · [statement](../DFVS/RamTicketProfile.lean#L123-L124) · [proof](../DFVS/RamTicketProfile.lean#L125-L128) | §15 |
| [`RamTicket.digits_append`](../DFVS/RamTicketProfile.lean#L130-L133) (private) · [statement](../DFVS/RamTicketProfile.lean#L130) · [proof](../DFVS/RamTicketProfile.lean#L131-L133) | §15 |
| [`RamTicket.sample_digits`](../DFVS/RamTicketProfile.lean#L135-L142) (private) · [statement](../DFVS/RamTicketProfile.lean#L135-L136) · [proof](../DFVS/RamTicketProfile.lean#L137-L142) | §15 |
| [`RamTicket.parse`](../DFVS/RamTicketProfile.lean#L146-L169) | §15 |
| [`RamTicket.widths`](../DFVS/RamTicketProfile.lean#L172) (private) | §15 |
| [`RamTicket.sizes`](../DFVS/RamTicketProfile.lean#L173) (private) | §15 |
| [`RamTicket.widths_bits`](../DFVS/RamTicketProfile.lean#L175-L177) (private) · [statement](../DFVS/RamTicketProfile.lean#L175) · [proof](../DFVS/RamTicketProfile.lean#L176-L177) | §15 |
| [`RamTicket.sizes_bits`](../DFVS/RamTicketProfile.lean#L179-L183) (private) · [statement](../DFVS/RamTicketProfile.lean#L179) · [proof](../DFVS/RamTicketProfile.lean#L180-L183) | §15 |
| [`RamTicket.parse_profile`](../DFVS/RamTicketProfile.lean#L185-L193) (private) · [statement](../DFVS/RamTicketProfile.lean#L185-L186) · [proof](../DFVS/RamTicketProfile.lean#L187-L193) | §15 |
| [`RamTicket.parse_vectors`](../DFVS/RamTicketProfile.lean#L195-L202) (private) · [statement](../DFVS/RamTicketProfile.lean#L195-L196) · [proof](../DFVS/RamTicketProfile.lean#L197-L202) | §15 |
| [`RamTicket.Outer`](../DFVS/RamTicketProfile.lean#L205) | [indexedticket L20](indexedticket.tex#L20) |
| [`RamTicket.parseOuter`](../DFVS/RamTicketProfile.lean#L207-L210) | §15 |
| [`RamTicket.parse_cost`](../DFVS/RamTicketProfile.lean#L212-L214) · [statement](../DFVS/RamTicketProfile.lean#L212) · [proof](../DFVS/RamTicketProfile.lean#L213-L214) | §15 |
| [`RamTicket.encode`](../DFVS/RamTicketProfile.lean#L216-L218) | §15 |
| [`RamTicket.parse_encode`](../DFVS/RamTicketProfile.lean#L220-L222) · [statement](../DFVS/RamTicketProfile.lean#L220) · [proof](../DFVS/RamTicketProfile.lean#L221-L222) | [indexedticket L32](indexedticket.tex#L32), [indexedticket L39](indexedticket.tex#L39) |
| [`RamTicket.encode_parse`](../DFVS/RamTicketProfile.lean#L224-L228) · [statement](../DFVS/RamTicketProfile.lean#L224-L225) · [proof](../DFVS/RamTicketProfile.lean#L226-L228) | [indexedticket L32](indexedticket.tex#L32), [indexedticket L39](indexedticket.tex#L39) |

### [RamTicket](../DFVS/RamTicket.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.Index.down`](../DFVS/RamTicket.lean#L23-L25) (private) | §15 |
| [`RamTicket.Index.down_list`](../DFVS/RamTicket.lean#L27-L34) (private) · [statement](../DFVS/RamTicket.lean#L27-L29) · [proof](../DFVS/RamTicket.lean#L30-L34) | §15 |
| [`RamTicket.Index.order`](../DFVS/RamTicket.lean#L37-L38) | §15 |
| [`RamTicket.Index.order_mem`](../DFVS/RamTicket.lean#L40-L42) · [statement](../DFVS/RamTicket.lean#L40) · [proof](../DFVS/RamTicket.lean#L41-L42) | §15 |
| [`RamTicket.Index.order_nodup`](../DFVS/RamTicket.lean#L44-L45) · [statement](../DFVS/RamTicket.lean#L44) · [proof](../DFVS/RamTicket.lean#L45) | [indexedticket L168](indexedticket.tex#L168) |
| [`RamTicket.Index.order_length`](../DFVS/RamTicket.lean#L47) · [statement](../DFVS/RamTicket.lean#L47) · [proof](../DFVS/RamTicket.lean#L47) | §15 |
| [`RamTicket.Index.walk`](../DFVS/RamTicket.lean#L52-L56) | §15 |
| [`RamTicket.Index.walk_list`](../DFVS/RamTicket.lean#L58-L63) (private) · [statement](../DFVS/RamTicket.lean#L58-L60) · [proof](../DFVS/RamTicket.lean#L61-L63) | §15 |
| [`RamTicket.Index.walk_result`](../DFVS/RamTicket.lean#L65-L75) · [statement](../DFVS/RamTicket.lean#L65-L66) · [proof](../DFVS/RamTicket.lean#L67-L75) | §15 |
| [`RamTicket.Index.walk_bound`](../DFVS/RamTicket.lean#L77-L93) · [statement](../DFVS/RamTicket.lean#L77-L79) · [proof](../DFVS/RamTicket.lean#L80-L93) | §15 |
| [`RamTicket.outer`](../DFVS/RamTicket.lean#L97-L98) | §15 |
| [`RamTicket.outer_limit`](../DFVS/RamTicket.lean#L100-L102) · [statement](../DFVS/RamTicket.lean#L100) · [proof](../DFVS/RamTicket.lean#L101-L102) | §15 |
| [`RamTicket.group`](../DFVS/RamTicket.lean#L105-L108) | §15 |
| [`RamTicket.schedule`](../DFVS/RamTicket.lean#L110-L111) | §15 |
| [`RamTicket.group_mem`](../DFVS/RamTicket.lean#L113-L128) · [statement](../DFVS/RamTicket.lean#L113-L114) · [proof](../DFVS/RamTicket.lean#L115-L128) | §15 |
| [`RamTicket.schedule_mem`](../DFVS/RamTicket.lean#L130-L132) · [statement](../DFVS/RamTicket.lean#L130) · [proof](../DFVS/RamTicket.lean#L131-L132) | §15 |
| [`RamTicket.schedule_nodup`](../DFVS/RamTicket.lean#L134-L149) · [statement](../DFVS/RamTicket.lean#L134) · [proof](../DFVS/RamTicket.lean#L135-L149) | §15 |
| [`RamTicket.schedule_perm`](../DFVS/RamTicket.lean#L151-L155) · [statement](../DFVS/RamTicket.lean#L151-L152) · [proof](../DFVS/RamTicket.lean#L153-L155) | [indexedticket L152](indexedticket.tex#L152), [indexedticket L160](indexedticket.tex#L160) |
| [`RamTicket.schedule_length`](../DFVS/RamTicket.lean#L157-L159) · [statement](../DFVS/RamTicket.lean#L157-L158) · [proof](../DFVS/RamTicket.lean#L159) | §15 |
| [`RamTicket.schedule_sharp`](../DFVS/RamTicket.lean#L161-L163) · [statement](../DFVS/RamTicket.lean#L161-L162) · [proof](../DFVS/RamTicket.lean#L163) | [indexedticket L152](indexedticket.tex#L152), [indexedticket L160](indexedticket.tex#L160) |
| [`RamTicket.emit`](../DFVS/RamTicket.lean#L165-L171) (private) | §15 |
| [`RamTicket.countedFold`](../DFVS/RamTicket.lean#L173-L174) | §15 |
| [`RamTicket.fold`](../DFVS/RamTicket.lean#L176-L177) | §15 |
| [`RamTicket.emit_result`](../DFVS/RamTicket.lean#L179-L185) (private) · [statement](../DFVS/RamTicket.lean#L179-L180) · [proof](../DFVS/RamTicket.lean#L181-L185) | §15 |
| [`RamTicket.fold_eq`](../DFVS/RamTicket.lean#L189-L191) · [statement](../DFVS/RamTicket.lean#L189-L190) · [proof](../DFVS/RamTicket.lean#L191) | [indexedticket L193](indexedticket.tex#L193) |
| [`RamTicket.price`](../DFVS/RamTicket.lean#L195) | §15 |
| [`RamTicket.emit_bound`](../DFVS/RamTicket.lean#L197-L216) (private) · [statement](../DFVS/RamTicket.lean#L197-L198) · [proof](../DFVS/RamTicket.lean#L199-L216) | §15 |
| [`RamTicket.total_price`](../DFVS/RamTicket.lean#L218-L227) (private) · [statement](../DFVS/RamTicket.lean#L218-L220) · [proof](../DFVS/RamTicket.lean#L221-L227) | §15 |
| [`RamTicket.countedFold_bound`](../DFVS/RamTicket.lean#L231-L237) · [statement](../DFVS/RamTicket.lean#L231-L233) · [proof](../DFVS/RamTicket.lean#L234-L237) | [indexedticket L194](indexedticket.tex#L194) |
| [`RamTicket.price_exp`](../DFVS/RamTicket.lean#L239-L251) · [statement](../DFVS/RamTicket.lean#L239) · [proof](../DFVS/RamTicket.lean#L240-L251) | §15 |
| [`RamTicket.countedFold_le`](../DFVS/RamTicket.lean#L254-L268) · [statement](../DFVS/RamTicket.lean#L254-L255) · [proof](../DFVS/RamTicket.lean#L256-L268) | §15 |

### [RamTicketLoop](../DFVS/RamTicketLoop.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.attach`](../DFVS/RamTicketLoop.lean#L19-L24) | §15 |
| [`RamTicket.val_attach`](../DFVS/RamTicketLoop.lean#L26) · [statement](../DFVS/RamTicketLoop.lean#L26) · [proof](../DFVS/RamTicketLoop.lean#L26) | §15 |
| [`RamTicket.time_attach`](../DFVS/RamTicketLoop.lean#L28-L37) · [statement](../DFVS/RamTicketLoop.lean#L28) · [proof](../DFVS/RamTicketLoop.lean#L29-L37) | §15 |
| [`RamTicket.Index.order_pair`](../DFVS/RamTicketLoop.lean#L40-L57) · [statement](../DFVS/RamTicketLoop.lean#L40-L41) · [proof](../DFVS/RamTicketLoop.lean#L42-L57) | [indexedticket L139](indexedticket.tex#L139) |
| [`RamTicket.Index.order_change`](../DFVS/RamTicketLoop.lean#L59-L61) · [statement](../DFVS/RamTicketLoop.lean#L59-L60) · [proof](../DFVS/RamTicketLoop.lean#L61) | §15 |
| [`RamTicket.Gen`](../DFVS/RamTicketLoop.lean#L63) | [indexedticket L208](indexedticket.tex#L208) |
| [`RamTicket.Spec.mk`](../DFVS/RamTicketLoop.lean#L67) | §15 |
| [`RamTicket.Spec`](../DFVS/RamTicketLoop.lean#L67-L72) | [indexedticket L208](indexedticket.tex#L208) |
| [`RamTicket.Spec.casesOn`](../DFVS/RamTicketLoop.lean#L67-L72) | §15 |
| [`RamTicket.Spec.rec`](../DFVS/RamTicketLoop.lean#L67-L72) | §15 |
| [`RamTicket.Spec.recOn`](../DFVS/RamTicketLoop.lean#L67-L72) | §15 |
| [`RamTicket.Spec.pos`](../DFVS/RamTicketLoop.lean#L68) | §15 |
| [`RamTicket.Spec.val`](../DFVS/RamTicketLoop.lean#L69) | §15 |
| [`RamTicket.Spec.time`](../DFVS/RamTicketLoop.lean#L71) | §15 |
| [`RamTicket.Gen.map`](../DFVS/RamTicketLoop.lean#L77-L78) | §15 |
| [`RamTicket.Gen.map_spec`](../DFVS/RamTicketLoop.lean#L80-L89) · [statement](../DFVS/RamTicketLoop.lean#L80) · [proof](../DFVS/RamTicketLoop.lean#L81-L89) | §15 |
| [`RamTicket.Gen.pair`](../DFVS/RamTicketLoop.lean#L91-L92) | §15 |
| [`RamTicket.Gen.pair_spec`](../DFVS/RamTicketLoop.lean#L94-L111) · [statement](../DFVS/RamTicketLoop.lean#L94-L95) · [proof](../DFVS/RamTicketLoop.lean#L96-L111) | [indexedticket L239](indexedticket.tex#L239) |
| [`RamTicket.Gen.down`](../DFVS/RamTicketLoop.lean#L113-L118) (private) | §15 |
| [`RamTicket.Gen.down_val`](../DFVS/RamTicketLoop.lean#L120-L128) (private) · [statement](../DFVS/RamTicketLoop.lean#L120-L123) · [proof](../DFVS/RamTicketLoop.lean#L124-L128) | §15 |
| [`RamTicket.Gen.down_time`](../DFVS/RamTicketLoop.lean#L130-L138) (private) · [statement](../DFVS/RamTicketLoop.lean#L130-L131) · [proof](../DFVS/RamTicketLoop.lean#L132-L138) | §15 |
| [`RamTicket.Gen.digit`](../DFVS/RamTicketLoop.lean#L140) | §15 |
| [`RamTicket.Gen.digit_spec`](../DFVS/RamTicketLoop.lean#L142-L154) · [statement](../DFVS/RamTicketLoop.lean#L142) · [proof](../DFVS/RamTicketLoop.lean#L143-L154) | [indexedticket L227](indexedticket.tex#L227) |
| [`RamTicket.Spec.relax`](../DFVS/RamTicketLoop.lean#L158-L161) · [statement](../DFVS/RamTicketLoop.lean#L158-L159) · [proof](../DFVS/RamTicketLoop.lean#L160-L161) | §15 |
| [`RamTicket.Gen.load`](../DFVS/RamTicketLoop.lean#L165-L167) | §15 |
| [`RamTicket.Gen.load_spec`](../DFVS/RamTicketLoop.lean#L169-L183) · [statement](../DFVS/RamTicketLoop.lean#L169-L171) · [proof](../DFVS/RamTicketLoop.lean#L172-L183) | §15 |
| [`RamTicket.Gen.radix`](../DFVS/RamTicketLoop.lean#L187-L188) | §15 |
| [`RamTicket.Gen.radix_spec`](../DFVS/RamTicketLoop.lean#L190-L194) · [statement](../DFVS/RamTicketLoop.lean#L190-L191) · [proof](../DFVS/RamTicketLoop.lean#L192-L194) | §15 |
| [`RamTicket.Gen.prepared_spec`](../DFVS/RamTicketLoop.lean#L196-L200) · [statement](../DFVS/RamTicketLoop.lean#L196-L198) · [proof](../DFVS/RamTicketLoop.lean#L199-L200) | §15 |
| [`RamTicket.Gen.cells`](../DFVS/RamTicketLoop.lean#L205-L210) | §15 |
| [`RamTicket.Gen.cells_spec`](../DFVS/RamTicketLoop.lean#L212-L232) · [statement](../DFVS/RamTicketLoop.lean#L212-L214) · [proof](../DFVS/RamTicketLoop.lean#L215-L232) | §15 |
| [`RamTicket.Gen.table`](../DFVS/RamTicketLoop.lean#L238-L243) | §15 |
| [`RamTicket.Gen.table_spec`](../DFVS/RamTicketLoop.lean#L245-L260) · [statement](../DFVS/RamTicketLoop.lean#L245-L248) · [proof](../DFVS/RamTicketLoop.lean#L249-L260) | [indexedticket L250](indexedticket.tex#L250) |

### [RamTicketScalar](../DFVS/RamTicketScalar.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.power`](../DFVS/RamTicketScalar.lean#L13) | §15 |
| [`RamTicket.power_eq`](../DFVS/RamTicketScalar.lean#L15) · [statement](../DFVS/RamTicketScalar.lean#L15) · [proof](../DFVS/RamTicketScalar.lean#L15) | §15 |
| [`RamTicket.towerAt`](../DFVS/RamTicketScalar.lean#L17) | §15 |
| [`RamTicket.towerAt_val`](../DFVS/RamTicketScalar.lean#L19-L23) · [statement](../DFVS/RamTicketScalar.lean#L19) · [proof](../DFVS/RamTicketScalar.lean#L20-L23) | §15 |
| [`RamTicket.towerAt_time`](../DFVS/RamTicketScalar.lean#L25) · [statement](../DFVS/RamTicketScalar.lean#L25) · [proof](../DFVS/RamTicketScalar.lean#L25) | §15 |
| [`RamTicket.periodAt`](../DFVS/RamTicketScalar.lean#L27-L29) | §15 |
| [`RamTicket.periodAt_val`](../DFVS/RamTicketScalar.lean#L31-L32) · [statement](../DFVS/RamTicketScalar.lean#L31) · [proof](../DFVS/RamTicketScalar.lean#L32) | §15 |
| [`RamTicket.periodAt_time`](../DFVS/RamTicketScalar.lean#L34-L35) · [statement](../DFVS/RamTicketScalar.lean#L34) · [proof](../DFVS/RamTicketScalar.lean#L35) | §15 |
| [`RamTicket.climb`](../DFVS/RamTicketScalar.lean#L37-L39) | §15 |
| [`RamTicket.climb_spec`](../DFVS/RamTicketScalar.lean#L41-L57) (private) · [statement](../DFVS/RamTicketScalar.lean#L41-L43) · [proof](../DFVS/RamTicketScalar.lean#L44-L57) | §15 |
| [`RamTicket.height`](../DFVS/RamTicketScalar.lean#L59) | §15 |
| [`RamTicket.height_spec`](../DFVS/RamTicketScalar.lean#L61-L64) · [statement](../DFVS/RamTicketScalar.lean#L61) · [proof](../DFVS/RamTicketScalar.lean#L62-L64) | [indexedticket L98](indexedticket.tex#L98) |
| [`RamTicket.chooseAt`](../DFVS/RamTicketScalar.lean#L68-L72) | §15 |
| [`RamTicket.chooseAt_val`](../DFVS/RamTicketScalar.lean#L74-L79) · [statement](../DFVS/RamTicketScalar.lean#L74) · [proof](../DFVS/RamTicketScalar.lean#L75-L79) | [indexedticket L263](indexedticket.tex#L263) |
| [`RamTicket.chooseAt_time`](../DFVS/RamTicketScalar.lean#L81-L83) · [statement](../DFVS/RamTicketScalar.lean#L81) · [proof](../DFVS/RamTicketScalar.lean#L82-L83) | [indexedticket L263](indexedticket.tex#L263) |
| [`RamTicket.span`](../DFVS/RamTicketScalar.lean#L85-L90) | §15 |
| [`RamTicket.span_range`](../DFVS/RamTicketScalar.lean#L92-L96) · [statement](../DFVS/RamTicketScalar.lean#L92-L93) · [proof](../DFVS/RamTicketScalar.lean#L94-L96) | §15 |
| [`RamTicket.span_Icc`](../DFVS/RamTicketScalar.lean#L98-L104) · [statement](../DFVS/RamTicketScalar.lean#L98-L99) · [proof](../DFVS/RamTicketScalar.lean#L100-L104) | §15 |
| [`RamTicket.span_time`](../DFVS/RamTicketScalar.lean#L106-L115) · [statement](../DFVS/RamTicketScalar.lean#L106-L108) · [proof](../DFVS/RamTicketScalar.lean#L109-L115) | §15 |
| [`RamTicket.anchorAt`](../DFVS/RamTicketScalar.lean#L117-L119) | §15 |
| [`RamTicket.anchorAt_val`](../DFVS/RamTicketScalar.lean#L121-L128) · [statement](../DFVS/RamTicketScalar.lean#L121-L122) · [proof](../DFVS/RamTicketScalar.lean#L123-L128) | §15 |
| [`RamTicket.anchorAt_time`](../DFVS/RamTicketScalar.lean#L130-L135) · [statement](../DFVS/RamTicketScalar.lean#L130-L131) · [proof](../DFVS/RamTicketScalar.lean#L132-L135) | §15 |
| [`RamTicket.score`](../DFVS/RamTicketScalar.lean#L137-L141) | §15 |
| [`RamTicket.score_val`](../DFVS/RamTicketScalar.lean#L143-L145) · [statement](../DFVS/RamTicketScalar.lean#L143-L144) · [proof](../DFVS/RamTicketScalar.lean#L145) | §15 |
| [`RamTicket.score_time`](../DFVS/RamTicketScalar.lean#L147-L154) · [statement](../DFVS/RamTicketScalar.lean#L147-L148) · [proof](../DFVS/RamTicketScalar.lean#L149-L154) | [indexedticket L105](indexedticket.tex#L105) |
| [`RamTicket.best`](../DFVS/RamTicketScalar.lean#L157-L164) | §15 |
| [`RamTicket.best_spec`](../DFVS/RamTicketScalar.lean#L166-L190) (private) · [statement](../DFVS/RamTicketScalar.lean#L166-L169) · [proof](../DFVS/RamTicketScalar.lean#L170-L190) | §15 |
| [`RamTicket.best_time`](../DFVS/RamTicketScalar.lean#L192-L202) · [statement](../DFVS/RamTicketScalar.lean#L192-L193) · [proof](../DFVS/RamTicketScalar.lean#L194-L202) | §15 |
| [`RamTicket.first_min`](../DFVS/RamTicketScalar.lean#L204-L215) (private) · [statement](../DFVS/RamTicketScalar.lean#L204-L206) · [proof](../DFVS/RamTicketScalar.lean#L207-L215) | §15 |
| [`RamTicket.best_offset`](../DFVS/RamTicketScalar.lean#L217-L223) (private) · [statement](../DFVS/RamTicketScalar.lean#L217-L218) · [proof](../DFVS/RamTicketScalar.lean#L219-L223) | [indexedticket L108](indexedticket.tex#L108) |
| [`RamTicket.layout`](../DFVS/RamTicketScalar.lean#L229-L233) | §15 |
| [`RamTicket.layout_val`](../DFVS/RamTicketScalar.lean#L235-L237) · [statement](../DFVS/RamTicketScalar.lean#L235) · [proof](../DFVS/RamTicketScalar.lean#L236-L237) | [indexedticket L84](indexedticket.tex#L84), [indexedticket L93](indexedticket.tex#L93) |
| [`RamTicket.layout_time`](../DFVS/RamTicketScalar.lean#L239-L257) · [statement](../DFVS/RamTicketScalar.lean#L239-L240) · [proof](../DFVS/RamTicketScalar.lean#L241-L257) | §15 |
| [`RamTicket.Meta.mk`](../DFVS/RamTicketScalar.lean#L259) | §15 |
| [`RamTicket.Meta.mk.noConfusion`](../DFVS/RamTicketScalar.lean#L259) | §15 |
| [`RamTicket.Meta`](../DFVS/RamTicketScalar.lean#L259-L263) | [indexedticket L77](indexedticket.tex#L77) |
| [`RamTicket.Meta.casesOn`](../DFVS/RamTicketScalar.lean#L259-L263) | §15 |
| [`RamTicket.Meta.noConfusion`](../DFVS/RamTicketScalar.lean#L259-L263) | §15 |
| [`RamTicket.Meta.rec`](../DFVS/RamTicketScalar.lean#L259-L263) | §15 |
| [`RamTicket.Meta.recOn`](../DFVS/RamTicketScalar.lean#L259-L263) | §15 |
| [`RamTicket.Meta.L`](../DFVS/RamTicketScalar.lean#L260) | §15 |
| [`RamTicket.Meta.r`](../DFVS/RamTicketScalar.lean#L261) | §15 |
| [`RamTicket.Meta.levels_eq`](../DFVS/RamTicketScalar.lean#L262) | §15 |
| [`RamTicket.Meta.offset_eq`](../DFVS/RamTicketScalar.lean#L263) | §15 |
| [`RamTicket.metadata`](../DFVS/RamTicketScalar.lean#L265-L267) | §15 |

### [RamTicketHierarchy](../DFVS/RamTicketHierarchy.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.prepare`](../DFVS/RamTicketHierarchy.lean#L16-L18) | [indexedticket L77](indexedticket.tex#L77) |
| [`RamTicket.prepare_time`](../DFVS/RamTicketHierarchy.lean#L20-L29) · [statement](../DFVS/RamTicketHierarchy.lean#L20) · [proof](../DFVS/RamTicketHierarchy.lean#L21-L29) | [indexedticket L84](indexedticket.tex#L84), [indexedticket L93](indexedticket.tex#L93) |
| [`RamTicket.Meta.begins`](../DFVS/RamTicketHierarchy.lean#L34-L35) | §15 |
| [`RamTicket.Meta.begins_iff`](../DFVS/RamTicketHierarchy.lean#L37-L39) · [statement](../DFVS/RamTicketHierarchy.lean#L37-L38) · [proof](../DFVS/RamTicketHierarchy.lean#L39) | §15 |
| [`RamTicket.Meta.start`](../DFVS/RamTicketHierarchy.lean#L41-L43) | §15 |
| [`RamTicket.Meta.start_val`](../DFVS/RamTicketHierarchy.lean#L45-L48) · [statement](../DFVS/RamTicketHierarchy.lean#L45-L46) · [proof](../DFVS/RamTicketHierarchy.lean#L47-L48) | §15 |
| [`RamTicket.Meta.start_time`](../DFVS/RamTicketHierarchy.lean#L50-L52) · [statement](../DFVS/RamTicketHierarchy.lean#L50) · [proof](../DFVS/RamTicketHierarchy.lean#L51-L52) | §15 |
| [`RamTicket.Meta.least`](../DFVS/RamTicketHierarchy.lean#L54-L58) (private) | §15 |
| [`RamTicket.Meta.least_time`](../DFVS/RamTicketHierarchy.lean#L60-L63) (private) · [statement](../DFVS/RamTicketHierarchy.lean#L60-L61) · [proof](../DFVS/RamTicketHierarchy.lean#L62-L63) | §15 |
| [`RamTicket.Meta.least_val`](../DFVS/RamTicketHierarchy.lean#L65-L93) (private) · [statement](../DFVS/RamTicketHierarchy.lean#L65-L68) · [proof](../DFVS/RamTicketHierarchy.lean#L69-L93) | §15 |
| [`RamTicket.Meta.last`](../DFVS/RamTicketHierarchy.lean#L95-L98) | §15 |
| [`RamTicket.Meta.last_val`](../DFVS/RamTicketHierarchy.lean#L100-L116) · [statement](../DFVS/RamTicketHierarchy.lean#L100) · [proof](../DFVS/RamTicketHierarchy.lean#L101-L116) | [indexedticket L119](indexedticket.tex#L119) |
| [`RamTicket.Meta.last_exact`](../DFVS/RamTicketHierarchy.lean#L118-L120) (private) · [statement](../DFVS/RamTicketHierarchy.lean#L118) · [proof](../DFVS/RamTicketHierarchy.lean#L119-L120) | §15 |
| [`RamTicket.Meta.last_time`](../DFVS/RamTicketHierarchy.lean#L122-L125) · [statement](../DFVS/RamTicketHierarchy.lean#L122) · [proof](../DFVS/RamTicketHierarchy.lean#L123-L125) | §15 |
| [`RamTicket.Meta.pos`](../DFVS/RamTicketHierarchy.lean#L127-L134) | §15 |
| [`RamTicket.Meta.pos_val`](../DFVS/RamTicketHierarchy.lean#L136-L137) · [statement](../DFVS/RamTicketHierarchy.lean#L136) · [proof](../DFVS/RamTicketHierarchy.lean#L137) | [indexedticket L122](indexedticket.tex#L122) |
| [`RamTicket.Meta.pos_time`](../DFVS/RamTicketHierarchy.lean#L139-L141) · [statement](../DFVS/RamTicketHierarchy.lean#L139) · [proof](../DFVS/RamTicketHierarchy.lean#L140-L141) | §15 |
| [`RamTicket.Meta.cnt`](../DFVS/RamTicketHierarchy.lean#L143) | §15 |
| [`RamTicket.Meta.cnt_val`](../DFVS/RamTicketHierarchy.lean#L145-L146) · [statement](../DFVS/RamTicketHierarchy.lean#L145) · [proof](../DFVS/RamTicketHierarchy.lean#L146) | §15 |
| [`RamTicket.Meta.cnt_time`](../DFVS/RamTicketHierarchy.lean#L148-L151) · [statement](../DFVS/RamTicketHierarchy.lean#L148) · [proof](../DFVS/RamTicketHierarchy.lean#L149-L151) | §15 |
| [`RamTicket.Meta.del`](../DFVS/RamTicketHierarchy.lean#L153) | §15 |
| [`RamTicket.Meta.del_val`](../DFVS/RamTicketHierarchy.lean#L155) · [statement](../DFVS/RamTicketHierarchy.lean#L155) · [proof](../DFVS/RamTicketHierarchy.lean#L155) | §15 |
| [`RamTicket.Meta.del_time`](../DFVS/RamTicketHierarchy.lean#L157-L159) · [statement](../DFVS/RamTicketHierarchy.lean#L157) · [proof](../DFVS/RamTicketHierarchy.lean#L158-L159) | §15 |
| [`RamTicket.Meta.interval`](../DFVS/RamTicketHierarchy.lean#L162-L165) (private) | §15 |
| [`RamTicket.Meta.interval_val`](../DFVS/RamTicketHierarchy.lean#L167-L180) (private) · [statement](../DFVS/RamTicketHierarchy.lean#L167-L168) · [proof](../DFVS/RamTicketHierarchy.lean#L169-L180) | §15 |
| [`RamTicket.Meta.interval_time`](../DFVS/RamTicketHierarchy.lean#L182-L192) (private) · [statement](../DFVS/RamTicketHierarchy.lean#L182-L183) · [proof](../DFVS/RamTicketHierarchy.lean#L184-L192) | §15 |
| [`RamTicket.Meta.width`](../DFVS/RamTicketHierarchy.lean#L194-L196) | §15 |
| [`RamTicket.Meta.width_val`](../DFVS/RamTicketHierarchy.lean#L198-L201) · [statement](../DFVS/RamTicketHierarchy.lean#L198) · [proof](../DFVS/RamTicketHierarchy.lean#L199-L201) | §15 |
| [`RamTicket.Meta.width_time`](../DFVS/RamTicketHierarchy.lean#L203-L206) · [statement](../DFVS/RamTicketHierarchy.lean#L203) · [proof](../DFVS/RamTicketHierarchy.lean#L204-L206) | [indexedticket L127](indexedticket.tex#L127) |
| [`RamTicket.Meta.budget`](../DFVS/RamTicketHierarchy.lean#L208) | §15 |
| [`RamTicket.Meta.budget_val`](../DFVS/RamTicketHierarchy.lean#L210-L211) · [statement](../DFVS/RamTicketHierarchy.lean#L210) · [proof](../DFVS/RamTicketHierarchy.lean#L211) | §15 |
| [`RamTicket.Meta.budget_time`](../DFVS/RamTicketHierarchy.lean#L213-L215) · [statement](../DFVS/RamTicketHierarchy.lean#L213) · [proof](../DFVS/RamTicketHierarchy.lean#L214-L215) | §15 |

### [RamTicketRows](../DFVS/RamTicketRows.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.gather`](../DFVS/RamTicketRows.lean#L13-L16) | §15 |
| [`RamTicket.gather_val`](../DFVS/RamTicketRows.lean#L18-L24) · [statement](../DFVS/RamTicketRows.lean#L18-L19) · [proof](../DFVS/RamTicketRows.lean#L20-L24) | §15 |
| [`RamTicket.gather_time`](../DFVS/RamTicketRows.lean#L26-L30) · [statement](../DFVS/RamTicketRows.lean#L26-L27) · [proof](../DFVS/RamTicketRows.lean#L28-L30) | §15 |
| [`RamTicket.keys_sorted`](../DFVS/RamTicketRows.lean#L32-L40) (private) · [statement](../DFVS/RamTicketRows.lean#L32-L35) · [proof](../DFVS/RamTicketRows.lean#L36-L40) | §15 |
| [`RamTicket.setKeys`](../DFVS/RamTicketRows.lean#L42-L43) | §15 |
| [`RamTicket.setKeys_val`](../DFVS/RamTicketRows.lean#L45-L55) · [statement](../DFVS/RamTicketRows.lean#L45-L47) · [proof](../DFVS/RamTicketRows.lean#L48-L55) | §15 |
| [`RamTicket.setKeys_time`](../DFVS/RamTicketRows.lean#L57-L58) · [statement](../DFVS/RamTicketRows.lean#L57-L58) · [proof](../DFVS/RamTicketRows.lean#L58) | §15 |
| [`RamTicket.fromZero`](../DFVS/RamTicketRows.lean#L60-L61) | §15 |
| [`RamTicket.fromZero_val`](../DFVS/RamTicketRows.lean#L63-L65) · [statement](../DFVS/RamTicketRows.lean#L63-L64) · [proof](../DFVS/RamTicketRows.lean#L65) | §15 |
| [`RamTicket.fromZero_time`](../DFVS/RamTicketRows.lean#L67-L68) · [statement](../DFVS/RamTicketRows.lean#L67-L68) · [proof](../DFVS/RamTicketRows.lean#L68) | §15 |
| [`RamTicket.fromOne`](../DFVS/RamTicketRows.lean#L70-L71) | §15 |
| [`RamTicket.fromOne_val`](../DFVS/RamTicketRows.lean#L73-L75) · [statement](../DFVS/RamTicketRows.lean#L73-L74) · [proof](../DFVS/RamTicketRows.lean#L75) | §15 |
| [`RamTicket.fromOne_time`](../DFVS/RamTicketRows.lean#L77) · [statement](../DFVS/RamTicketRows.lean#L77) · [proof](../DFVS/RamTicketRows.lean#L77) | §15 |
| [`RamTicket.finKeys`](../DFVS/RamTicketRows.lean#L79-L82) | §15 |
| [`RamTicket.finKeys_val`](../DFVS/RamTicketRows.lean#L84-L95) · [statement](../DFVS/RamTicketRows.lean#L84-L85) · [proof](../DFVS/RamTicketRows.lean#L86-L95) | §15 |
| [`RamTicket.finKeys_time`](../DFVS/RamTicketRows.lean#L97-L99) · [statement](../DFVS/RamTicketRows.lean#L97-L98) · [proof](../DFVS/RamTicketRows.lean#L99) | §15 |
| [`RamTicket.Meta.rowKeys`](../DFVS/RamTicketRows.lean#L104-L107) | §15 |
| [`RamTicket.Meta.rowKeys_val`](../DFVS/RamTicketRows.lean#L109-L112) · [statement](../DFVS/RamTicketRows.lean#L109-L110) · [proof](../DFVS/RamTicketRows.lean#L111-L112) | §15 |
| [`RamTicket.Meta.rowKeys_time`](../DFVS/RamTicketRows.lean#L114-L115) · [statement](../DFVS/RamTicketRows.lean#L114) · [proof](../DFVS/RamTicketRows.lean#L115) | §15 |

### [RamTicketInner](../DFVS/RamTicketInner.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.unitCost`](../DFVS/RamTicketInner.lean#L14) (private) | §15 |
| [`RamTicket.tabCost`](../DFVS/RamTicketInner.lean#L15) (private) | §15 |
| [`RamTicket.tab_spec`](../DFVS/RamTicketInner.lean#L17-L26) (private) · [statement](../DFVS/RamTicketInner.lean#L17-L22) · [proof](../DFVS/RamTicketInner.lean#L23-L26) | §15 |
| [`RamTicket.Meta.maskRadix`](../DFVS/RamTicketInner.lean#L31-L34) | §15 |
| [`RamTicket.Meta.maskRadix_val`](../DFVS/RamTicketInner.lean#L36-L38) · [statement](../DFVS/RamTicketInner.lean#L36-L37) · [proof](../DFVS/RamTicketInner.lean#L38) | §15 |
| [`RamTicket.Meta.maskLoops`](../DFVS/RamTicketInner.lean#L40-L42) | §15 |
| [`RamTicket.Meta.maskLoops_spec`](../DFVS/RamTicketInner.lean#L44-L57) · [statement](../DFVS/RamTicketInner.lean#L44) · [proof](../DFVS/RamTicketInner.lean#L45-L57) | §15 |
| [`RamTicket.Meta.cutRadix`](../DFVS/RamTicketInner.lean#L59-L61) | §15 |
| [`RamTicket.Meta.cutRadix_val`](../DFVS/RamTicketInner.lean#L63-L65) · [statement](../DFVS/RamTicketInner.lean#L63) · [proof](../DFVS/RamTicketInner.lean#L64-L65) | §15 |
| [`RamTicket.Meta.cutLoops`](../DFVS/RamTicketInner.lean#L67-L69) | §15 |
| [`RamTicket.Meta.cutLoops_spec`](../DFVS/RamTicketInner.lean#L71-L79) · [statement](../DFVS/RamTicketInner.lean#L71) · [proof](../DFVS/RamTicketInner.lean#L72-L79) | §15 |
| [`RamTicket.Meta.optionRadix`](../DFVS/RamTicketInner.lean#L81-L86) | §15 |
| [`RamTicket.Meta.optionRadix_val`](../DFVS/RamTicketInner.lean#L88-L94) · [statement](../DFVS/RamTicketInner.lean#L88) · [proof](../DFVS/RamTicketInner.lean#L89-L94) | §15 |
| [`RamTicket.Meta.options_pos`](../DFVS/RamTicketInner.lean#L96-L101) (private) · [statement](../DFVS/RamTicketInner.lean#L96) · [proof](../DFVS/RamTicketInner.lean#L97-L101) | §15 |
| [`RamTicket.Meta.slotLoop`](../DFVS/RamTicketInner.lean#L106-L111) (private) | §15 |
| [`RamTicket.Meta.splitLoop`](../DFVS/RamTicketInner.lean#L113-L115) | §15 |
| [`RamTicket.Meta.splitCost`](../DFVS/RamTicketInner.lean#L117) (private) | §15 |
| [`RamTicket.Meta.splitLoop_spec`](../DFVS/RamTicketInner.lean#L119-L140) · [statement](../DFVS/RamTicketInner.lean#L119-L120) · [proof](../DFVS/RamTicketInner.lean#L121-L140) | §15 |
| [`RamTicket.Meta.rowLoop`](../DFVS/RamTicketInner.lean#L142-L143) | §15 |
| [`RamTicket.Meta.rowLoop_spec`](../DFVS/RamTicketInner.lean#L145-L153) · [statement](../DFVS/RamTicketInner.lean#L145-L147) · [proof](../DFVS/RamTicketInner.lean#L148-L153) | §15 |
| [`RamTicket.Meta.planLoops`](../DFVS/RamTicketInner.lean#L155-L156) | §15 |
| [`RamTicket.Meta.planLoops_spec`](../DFVS/RamTicketInner.lean#L158-L166) · [statement](../DFVS/RamTicketInner.lean#L158-L159) · [proof](../DFVS/RamTicketInner.lean#L160-L166) | §15 |
| [`RamTicket.Meta.loops`](../DFVS/RamTicketInner.lean#L168-L169) | §15 |
| [`RamTicket.Meta.loops_spec`](../DFVS/RamTicketInner.lean#L171-L176) · [statement](../DFVS/RamTicketInner.lean#L171) · [proof](../DFVS/RamTicketInner.lean#L172-L176) | [indexedticket L217](indexedticket.tex#L217), [indexedticket L223](indexedticket.tex#L223) |
| [`RamTicket.tickets`](../DFVS/RamTicketInner.lean#L180-L182) | §15 |
| [`RamTicket.tickets_spec`](../DFVS/RamTicketInner.lean#L184-L207) · [statement](../DFVS/RamTicketInner.lean#L184-L185) · [proof](../DFVS/RamTicketInner.lean#L186-L207) | [indexedticket L217](indexedticket.tex#L217), [indexedticket L223](indexedticket.tex#L223) |

### [RamTicketParse](../DFVS/RamTicketParse.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.parseBits`](../DFVS/RamTicketParse.lean#L14-L18) | §15 |
| [`RamTicket.parseBits_val`](../DFVS/RamTicketParse.lean#L20-L21) · [statement](../DFVS/RamTicketParse.lean#L20) · [proof](../DFVS/RamTicketParse.lean#L21) | §15 |
| [`RamTicket.parseBits_time`](../DFVS/RamTicketParse.lean#L23-L25) · [statement](../DFVS/RamTicketParse.lean#L23) · [proof](../DFVS/RamTicketParse.lean#L24-L25) | §15 |
| [`RamTicket.store`](../DFVS/RamTicketParse.lean#L27-L28) | §15 |
| [`RamTicket.store_val`](../DFVS/RamTicketParse.lean#L30-L38) · [statement](../DFVS/RamTicketParse.lean#L30-L31) · [proof](../DFVS/RamTicketParse.lean#L32-L38) | §15 |
| [`RamTicket.store_size`](../DFVS/RamTicketParse.lean#L40-L41) · [statement](../DFVS/RamTicketParse.lean#L40) · [proof](../DFVS/RamTicketParse.lean#L41) | §15 |
| [`RamTicket.store_time`](../DFVS/RamTicketParse.lean#L43-L44) · [statement](../DFVS/RamTicketParse.lean#L43) · [proof](../DFVS/RamTicketParse.lean#L44) | §15 |
| [`RamTicket.cell`](../DFVS/RamTicketParse.lean#L46-L47) | §15 |
| [`RamTicket.cell_store`](../DFVS/RamTicketParse.lean#L49-L56) · [statement](../DFVS/RamTicketParse.lean#L49-L50) · [proof](../DFVS/RamTicketParse.lean#L51-L56) | §15 |
| [`RamTicket.total`](../DFVS/RamTicketParse.lean#L58-L59) (private) | §15 |
| [`RamTicket.total_val`](../DFVS/RamTicketParse.lean#L61-L65) (private) · [statement](../DFVS/RamTicketParse.lean#L61-L62) · [proof](../DFVS/RamTicketParse.lean#L63-L65) | §15 |
| [`RamTicket.total_time`](../DFVS/RamTicketParse.lean#L67-L68) (private) · [statement](../DFVS/RamTicketParse.lean#L67) · [proof](../DFVS/RamTicketParse.lean#L68) | §15 |
| [`RamTicket.validate`](../DFVS/RamTicketParse.lean#L70-L90) (private) | §15 |
| [`RamTicket.validate_val`](../DFVS/RamTicketParse.lean#L92-L101) (private) · [statement](../DFVS/RamTicketParse.lean#L92-L95) · [proof](../DFVS/RamTicketParse.lean#L96-L101) | §15 |
| [`RamTicket.validate_time`](../DFVS/RamTicketParse.lean#L103-L109) (private) · [statement](../DFVS/RamTicketParse.lean#L103-L105) · [proof](../DFVS/RamTicketParse.lean#L106-L109) | §15 |
| [`RamTicket.parser`](../DFVS/RamTicketParse.lean#L111-L120) | [indexedticket L20](indexedticket.tex#L20) |
| [`RamTicket.parser_val`](../DFVS/RamTicketParse.lean#L122-L125) · [statement](../DFVS/RamTicketParse.lean#L122) · [proof](../DFVS/RamTicketParse.lean#L123-L125) | §15 |
| [`RamTicket.parser_time`](../DFVS/RamTicketParse.lean#L127-L142) · [statement](../DFVS/RamTicketParse.lean#L127) · [proof](../DFVS/RamTicketParse.lean#L128-L142) | §15 |

### [RamTicketProgram](../DFVS/RamTicketProgram.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.fields`](../DFVS/RamTicketProgram.lean#L20-L27) (private) | §15 |
| [`RamTicket.fields_eq`](../DFVS/RamTicketProgram.lean#L29-L31) (private) · [statement](../DFVS/RamTicketProgram.lean#L29-L30) · [proof](../DFVS/RamTicketProgram.lean#L31) | §15 |
| [`RamTicket.batch`](../DFVS/RamTicketProgram.lean#L33-L37) (private) | §15 |
| [`RamTicket.batch_val`](../DFVS/RamTicketProgram.lean#L39-L46) (private) · [statement](../DFVS/RamTicketProgram.lean#L39-L40) · [proof](../DFVS/RamTicketProgram.lean#L41-L46) | §15 |
| [`RamTicket.batch_time`](../DFVS/RamTicketProgram.lean#L48-L62) (private) · [statement](../DFVS/RamTicketProgram.lean#L48-L51) · [proof](../DFVS/RamTicketProgram.lean#L52-L62) | §15 |
| [`RamTicket.countdown`](../DFVS/RamTicketProgram.lean#L66-L71) (private) | §15 |
| [`RamTicket.block`](../DFVS/RamTicketProgram.lean#L73-L74) (private) | §15 |
| [`RamTicket.block_succ`](../DFVS/RamTicketProgram.lean#L76-L80) (private) · [statement](../DFVS/RamTicketProgram.lean#L76-L78) · [proof](../DFVS/RamTicketProgram.lean#L79-L80) | §15 |
| [`RamTicket.block_all`](../DFVS/RamTicketProgram.lean#L82-L84) (private) · [statement](../DFVS/RamTicketProgram.lean#L82-L83) · [proof](../DFVS/RamTicketProgram.lean#L84) | §15 |
| [`RamTicket.countdown_val`](../DFVS/RamTicketProgram.lean#L86-L91) (private) · [statement](../DFVS/RamTicketProgram.lean#L86-L88) · [proof](../DFVS/RamTicketProgram.lean#L89-L91) | §15 |
| [`RamTicket.countdown_time`](../DFVS/RamTicketProgram.lean#L93-L105) (private) · [statement](../DFVS/RamTicketProgram.lean#L93-L97) · [proof](../DFVS/RamTicketProgram.lean#L98-L105) | §15 |
| [`RamTicket.program`](../DFVS/RamTicketProgram.lean#L107-L108) | §15 |
| [`RamTicket.program_val`](../DFVS/RamTicketProgram.lean#L110-L114) · [statement](../DFVS/RamTicketProgram.lean#L110-L111) · [proof](../DFVS/RamTicketProgram.lean#L112-L114) | [indexedticket L286](indexedticket.tex#L286), [indexedticket L295](indexedticket.tex#L295) |
| [`RamTicket.program_exact_bound`](../DFVS/RamTicketProgram.lean#L118-L128) · [statement](../DFVS/RamTicketProgram.lean#L118-L121) · [proof](../DFVS/RamTicketProgram.lean#L122-L128) | §15 |
| [`RamTicket.overhead`](../DFVS/RamTicketProgram.lean#L130-L149) (private) · [statement](../DFVS/RamTicketProgram.lean#L130-L132) · [proof](../DFVS/RamTicketProgram.lean#L133-L149) | §15 |
| [`RamTicket.program_time`](../DFVS/RamTicketProgram.lean#L151-L158) · [statement](../DFVS/RamTicketProgram.lean#L151-L154) · [proof](../DFVS/RamTicketProgram.lean#L155-L158) | [indexedticket L286](indexedticket.tex#L286), [indexedticket L295](indexedticket.tex#L295) |

### [RamTicketWords](../DFVS/RamTicketWords.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamTicket.wordBits`](../DFVS/RamTicketWords.lean#L17) | [indexedticket L317](indexedticket.tex#L317) |
| [`RamTicket.Fits`](../DFVS/RamTicketWords.lean#L19) | [indexedticket L317](indexedticket.tex#L317) |
| [`RamTicket.Fits.down`](../DFVS/RamTicketWords.lean#L21) · [statement](../DFVS/RamTicketWords.lean#L21) · [proof](../DFVS/RamTicketWords.lean#L21) | §15 |
| [`RamTicket.small`](../DFVS/RamTicketWords.lean#L23-L24) (private) · [statement](../DFVS/RamTicketWords.lean#L23) · [proof](../DFVS/RamTicketWords.lean#L24) | §15 |
| [`RamTicket.power_fits`](../DFVS/RamTicketWords.lean#L26-L27) (private) · [statement](../DFVS/RamTicketWords.lean#L26) · [proof](../DFVS/RamTicketWords.lean#L27) | §15 |
| [`RamTicket.counter_fits`](../DFVS/RamTicketWords.lean#L29-L33) · [statement](../DFVS/RamTicketWords.lean#L29-L30) · [proof](../DFVS/RamTicketWords.lean#L31-L33) | [indexedticket L333](indexedticket.tex#L333) |
| [`RamTicket.unpack_digits`](../DFVS/RamTicketWords.lean#L36-L49) · [statement](../DFVS/RamTicketWords.lean#L36) · [proof](../DFVS/RamTicketWords.lean#L37-L49) | §15 |
| [`RamTicket.read_sum`](../DFVS/RamTicketWords.lean#L51-L69) (private) · [statement](../DFVS/RamTicketWords.lean#L51-L52) · [proof](../DFVS/RamTicketWords.lean#L53-L69) | §15 |
| [`RamTicket.validation_fits`](../DFVS/RamTicketWords.lean#L72-L77) · [statement](../DFVS/RamTicketWords.lean#L72-L74) · [proof](../DFVS/RamTicketWords.lean#L75-L77) | [indexedticket L336](indexedticket.tex#L336) |
| [`RamTicket.tower_fits`](../DFVS/RamTicketWords.lean#L81-L84) · [statement](../DFVS/RamTicketWords.lean#L81-L82) · [proof](../DFVS/RamTicketWords.lean#L83-L84) | [indexedticket L325](indexedticket.tex#L325), [indexedticket L331](indexedticket.tex#L331) |
| [`RamTicket.score_bound`](../DFVS/RamTicketWords.lean#L88-L98) · [statement](../DFVS/RamTicketWords.lean#L88) · [proof](../DFVS/RamTicketWords.lean#L89-L98) | [indexedticket L346](indexedticket.tex#L346) |
| [`RamTicket.score_fits`](../DFVS/RamTicketWords.lean#L100-L105) · [statement](../DFVS/RamTicketWords.lean#L100) · [proof](../DFVS/RamTicketWords.lean#L101-L105) | §15 |
| [`RamTicket.choose_fits`](../DFVS/RamTicketWords.lean#L107-L112) · [statement](../DFVS/RamTicketWords.lean#L107-L108) · [proof](../DFVS/RamTicketWords.lean#L109-L112) | §15 |
| [`RamTicket.mask_fits`](../DFVS/RamTicketWords.lean#L114-L116) · [statement](../DFVS/RamTicketWords.lean#L114) · [proof](../DFVS/RamTicketWords.lean#L115-L116) | [indexedticket L348](indexedticket.tex#L348) |
| [`RamTicket.cut_fits`](../DFVS/RamTicketWords.lean#L118-L121) · [statement](../DFVS/RamTicketWords.lean#L118) · [proof](../DFVS/RamTicketWords.lean#L119-L121) | [indexedticket L348](indexedticket.tex#L348) |
| [`RamTicket.option_fits`](../DFVS/RamTicketWords.lean#L124-L137) · [statement](../DFVS/RamTicketWords.lean#L124-L128) · [proof](../DFVS/RamTicketWords.lean#L129-L137) | [indexedticket L325](indexedticket.tex#L325), [indexedticket L331](indexedticket.tex#L331) |
| [`RamTicket.wordBits_le`](../DFVS/RamTicketWords.lean#L139-L142) · [statement](../DFVS/RamTicketWords.lean#L139-L140) · [proof](../DFVS/RamTicketWords.lean#L141-L142) | [indexedticket L354](indexedticket.tex#L354) |

## [16. Executing one branch](indexedsweep.tex)

### [RamSides](../DFVS/RamSides.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.path`](../DFVS/RamSides.lean#L18-L35) | [indexedsweep L12](indexedsweep.tex#L12) |
| [`Indexed.Data.pivotOf`](../DFVS/RamSides.lean#L37) | §16 |
| [`Indexed.Data.tree`](../DFVS/RamSides.lean#L39-L41) | §16 |
| [`Indexed.Data.side`](../DFVS/RamSides.lean#L43) | [indexedsweep L12](indexedsweep.tex#L12) |
| [`Indexed.Data.leaves`](../DFVS/RamSides.lean#L45) | §16 |
| [`Indexed.Data.Valid.pivotOf`](../DFVS/RamSides.lean#L49-L51) · [statement](../DFVS/RamSides.lean#L49-L50) · [proof](../DFVS/RamSides.lean#L51) | §16 |
| [`Indexed.Data.pick_eq`](../DFVS/RamSides.lean#L53-L56) (private) · [statement](../DFVS/RamSides.lean#L53-L55) · [proof](../DFVS/RamSides.lean#L56) | §16 |
| [`Indexed.Data.Valid.path_time`](../DFVS/RamSides.lean#L58-L88) · [statement](../DFVS/RamSides.lean#L58-L59) · [proof](../DFVS/RamSides.lean#L60-L88) | §16 |
| [`Indexed.Data.Valid.tree_iff`](../DFVS/RamSides.lean#L90-L123) · [statement](../DFVS/RamSides.lean#L90-L92) · [proof](../DFVS/RamSides.lean#L93-L123) | §16 |
| [`Indexed.Data.Valid.side_iff`](../DFVS/RamSides.lean#L126-L130) · [statement](../DFVS/RamSides.lean#L126-L128) · [proof](../DFVS/RamSides.lean#L129-L130) | [indexedsweep L25](indexedsweep.tex#L25), [indexedsweep L32](indexedsweep.tex#L32) |
| [`Indexed.Data.leaves_card`](../DFVS/RamSides.lean#L132-L136) · [statement](../DFVS/RamSides.lean#L132) · [proof](../DFVS/RamSides.lean#L133-L136) | §16 |
| [`Indexed.Data.Valid.cover`](../DFVS/RamSides.lean#L138-L148) · [statement](../DFVS/RamSides.lean#L138-L140) · [proof](../DFVS/RamSides.lean#L141-L148) | [indexedsweep L25](indexedsweep.tex#L25), [indexedsweep L32](indexedsweep.tex#L32) |
| [`Indexed.Data.Valid.side_time`](../DFVS/RamSides.lean#L150-L159) · [statement](../DFVS/RamSides.lean#L150-L151) · [proof](../DFVS/RamSides.lean#L152-L159) | [indexedsweep L25](indexedsweep.tex#L25), [indexedsweep L32](indexedsweep.tex#L32) |

### [RamPool](../DFVS/RamPool.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.chooseCut`](../DFVS/RamPool.lean#L17-L22) | §16 |
| [`Indexed.Data.vol_pos`](../DFVS/RamPool.lean#L26) · [statement](../DFVS/RamPool.lean#L26) · [proof](../DFVS/RamPool.lean#L26) | §16 |
| [`Indexed.Data.small`](../DFVS/RamPool.lean#L28-L29) · [statement](../DFVS/RamPool.lean#L28) · [proof](../DFVS/RamPool.lean#L29) | §16 |
| [`Indexed.Data.unit_cost`](../DFVS/RamPool.lean#L31-L32) · [statement](../DFVS/RamPool.lean#L31) · [proof](../DFVS/RamPool.lean#L32) | §16 |
| [`Indexed.Data.Valid.chooseCut_time`](../DFVS/RamPool.lean#L36-L47) · [statement](../DFVS/RamPool.lean#L36-L37) · [proof](../DFVS/RamPool.lean#L38-L47) | [indexedsweep L49](indexedsweep.tex#L49), [indexedsweep L55](indexedsweep.tex#L55) |
| [`Indexed.Data.Valid.chooseCut_exists`](../DFVS/RamPool.lean#L49-L62) · [statement](../DFVS/RamPool.lean#L49-L52) · [proof](../DFVS/RamPool.lean#L53-L62) | [indexedsweep L49](indexedsweep.tex#L49), [indexedsweep L55](indexedsweep.tex#L55) |
| [`Indexed.Data.anyPath`](../DFVS/RamPool.lean#L64-L68) | §16 |
| [`Indexed.Data.anyPath_spec`](../DFVS/RamPool.lean#L70-L80) · [statement](../DFVS/RamPool.lean#L70-L71) · [proof](../DFVS/RamPool.lean#L72-L80) | §16 |
| [`Indexed.Data.anyPath_time`](../DFVS/RamPool.lean#L82-L91) · [statement](../DFVS/RamPool.lean#L82-L83) · [proof](../DFVS/RamPool.lean#L84-L91) | §16 |
| [`Indexed.Data.radix`](../DFVS/RamPool.lean#L93) | §16 |
| [`Indexed.Data.val_radix`](../DFVS/RamPool.lean#L95-L99) · [statement](../DFVS/RamPool.lean#L95) · [proof](../DFVS/RamPool.lean#L96-L99) | §16 |
| [`Indexed.Data.witness`](../DFVS/RamPool.lean#L102-L109) | [indexedsweep L73](indexedsweep.tex#L73) |
| [`Indexed.Data.test`](../DFVS/RamPool.lean#L111-L116) | [indexedsweep L73](indexedsweep.tex#L73) |
| [`Indexed.Data.Valid.witness_iff`](../DFVS/RamPool.lean#L121-L136) · [statement](../DFVS/RamPool.lean#L121-L123) · [proof](../DFVS/RamPool.lean#L124-L136) | §16 |
| [`Indexed.Data.Valid.test_iff`](../DFVS/RamPool.lean#L138-L156) · [statement](../DFVS/RamPool.lean#L138-L140) · [proof](../DFVS/RamPool.lean#L141-L156) | [indexedsweep L96](indexedsweep.tex#L96), [indexedsweep L101](indexedsweep.tex#L101) |
| [`Indexed.Data.Valid.trace_family`](../DFVS/RamPool.lean#L158-L170) · [statement](../DFVS/RamPool.lean#L158-L160) · [proof](../DFVS/RamPool.lean#L161-L170) | [indexedsweep L96](indexedsweep.tex#L96), [indexedsweep L101](indexedsweep.tex#L101) |
| [`Indexed.Data.Valid.witness_time`](../DFVS/RamPool.lean#L172-L185) · [statement](../DFVS/RamPool.lean#L172-L173) · [proof](../DFVS/RamPool.lean#L174-L185) | §16 |
| [`Indexed.Data.Valid.test_time`](../DFVS/RamPool.lean#L187-L209) · [statement](../DFVS/RamPool.lean#L187-L188) · [proof](../DFVS/RamPool.lean#L189-L209) | [indexedsweep L134](indexedsweep.tex#L134) |
| [`Indexed.Data.traceChoice`](../DFVS/RamPool.lean#L216-L221) | §16 |
| [`Indexed.Data.Valid.trace_exists`](../DFVS/RamPool.lean#L225-L236) · [statement](../DFVS/RamPool.lean#L225-L228) · [proof](../DFVS/RamPool.lean#L229-L236) | [indexedsweep L117](indexedsweep.tex#L117), [indexedsweep L126](indexedsweep.tex#L126) |
| [`Indexed.Data.Valid.trace_time`](../DFVS/RamPool.lean#L238-L264) · [statement](../DFVS/RamPool.lean#L238-L239) · [proof](../DFVS/RamPool.lean#L240-L264) | [indexedsweep L117](indexedsweep.tex#L117), [indexedsweep L126](indexedsweep.tex#L126) |

### [RamColor](../DFVS/RamColor.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.hasSize`](../DFVS/RamColor.lean#L13-L15) | §16 |
| [`Indexed.Data.thin`](../DFVS/RamColor.lean#L17-L19) | §16 |
| [`Indexed.Data.hasSize_time`](../DFVS/RamColor.lean#L22-L23) · [statement](../DFVS/RamColor.lean#L22-L23) · [proof](../DFVS/RamColor.lean#L23) | §16 |
| [`Indexed.Data.thin_time`](../DFVS/RamColor.lean#L25-L39) · [statement](../DFVS/RamColor.lean#L25-L26) · [proof](../DFVS/RamColor.lean#L27-L39) | [indexedsweep L148](indexedsweep.tex#L148) |
| [`Indexed.Data.rankStep`](../DFVS/RamColor.lean#L41-L42) | §16 |
| [`Indexed.Data.ranks`](../DFVS/RamColor.lean#L44) | §16 |
| [`Indexed.Data.ranks_count`](../DFVS/RamColor.lean#L46-L49) · [statement](../DFVS/RamColor.lean#L46) · [proof](../DFVS/RamColor.lean#L47-L49) | §16 |
| [`Indexed.Data.ranks_key`](../DFVS/RamColor.lean#L51-L65) · [statement](../DFVS/RamColor.lean#L51-L52) · [proof](../DFVS/RamColor.lean#L53-L65) | §16 |
| [`Indexed.Data.color`](../DFVS/RamColor.lean#L67-L71) | [indexedsweep L142](indexedsweep.tex#L142) |
| [`Indexed.Data.color_time`](../DFVS/RamColor.lean#L73-L78) · [statement](../DFVS/RamColor.lean#L73-L74) · [proof](../DFVS/RamColor.lean#L75-L78) | [indexedsweep L156](indexedsweep.tex#L156) |
| [`Indexed.Data.Valid.thin_exists`](../DFVS/RamColor.lean#L82-L92) · [statement](../DFVS/RamColor.lean#L82-L84) · [proof](../DFVS/RamColor.lean#L85-L92) | [indexedsweep L159](indexedsweep.tex#L159), [indexedsweep L166](indexedsweep.tex#L166) |
| [`Indexed.Data.Valid.color_exists`](../DFVS/RamColor.lean#L94-L122) · [statement](../DFVS/RamColor.lean#L94-L96) · [proof](../DFVS/RamColor.lean#L97-L122) | [indexedsweep L159](indexedsweep.tex#L159), [indexedsweep L166](indexedsweep.tex#L166) |

### [RamWalk](../DFVS/RamWalk.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.children`](../DFVS/RamWalk.lean#L17-L24) | §16 |
| [`Indexed.children_val`](../DFVS/RamWalk.lean#L26-L34) · [statement](../DFVS/RamWalk.lean#L26-L27) · [proof](../DFVS/RamWalk.lean#L28-L34) | §16 |
| [`Indexed.children_time`](../DFVS/RamWalk.lean#L36-L69) · [statement](../DFVS/RamWalk.lean#L36-L41) · [proof](../DFVS/RamWalk.lean#L42-L69) | [indexedsweep L246](indexedsweep.tex#L246) |
| [`Indexed.State`](../DFVS/RamWalk.lean#L71) | §16 |
| [`Indexed.Data.nested`](../DFVS/RamWalk.lean#L75-L82) | [indexedsweep L142](indexedsweep.tex#L142) |
| [`Indexed.Data.bottom`](../DFVS/RamWalk.lean#L84-L91) | [indexedsweep L176](indexedsweep.tex#L176) |
| [`Indexed.Data.divideAt`](../DFVS/RamWalk.lean#L93-L99) | [indexedsweep L176](indexedsweep.tex#L176) |
| [`Indexed.Data.traverse`](../DFVS/RamWalk.lean#L101-L115) | [indexedsweep L176](indexedsweep.tex#L176) |
| [`Indexed.Data.run`](../DFVS/RamWalk.lean#L117) | §16 |

### [RamFaithful](../DFVS/RamFaithful.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.Valid.divideAt_val`](../DFVS/RamFaithful.lean#L12-L24) · [statement](../DFVS/RamFaithful.lean#L12-L17) · [proof](../DFVS/RamFaithful.lean#L18-L24) | §16 |
| [`Indexed.Data.traverse_succ`](../DFVS/RamFaithful.lean#L26-L35) · [statement](../DFVS/RamFaithful.lean#L26-L32) · [proof](../DFVS/RamFaithful.lean#L33-L35) | §16 |
| [`Indexed.Realize.atLayer`](../DFVS/RamFaithful.lean#L42) | §16 |
| [`Indexed.Realize.nested_exists`](../DFVS/RamFaithful.lean#L45-L69) · [statement](../DFVS/RamFaithful.lean#L45-L46) · [proof](../DFVS/RamFaithful.lean#L47-L69) | [indexedsweep L195](indexedsweep.tex#L195) |
| [`Indexed.Realize.oneCut`](../DFVS/RamFaithful.lean#L72-L81) · [statement](../DFVS/RamFaithful.lean#L72-L75) · [proof](../DFVS/RamFaithful.lean#L76-L81) | §16 |
| [`Indexed.Realize.bottom_exists`](../DFVS/RamFaithful.lean#L84-L101) · [statement](../DFVS/RamFaithful.lean#L84-L85) · [proof](../DFVS/RamFaithful.lean#L86-L101) | [indexedsweep L199](indexedsweep.tex#L199) |
| [`Indexed.Realize.Covers`](../DFVS/RamFaithful.lean#L104-L109) | §16 |
| [`Indexed.Realize.split_exists`](../DFVS/RamFaithful.lean#L112-L182) · [statement](../DFVS/RamFaithful.lean#L112-L113) · [proof](../DFVS/RamFaithful.lean#L114-L182) | [indexedsweep L210](indexedsweep.tex#L210) |
| [`Indexed.Realize.Faithful.mk`](../DFVS/RamFaithful.lean#L185) | §16 |
| [`Indexed.Realize.Faithful`](../DFVS/RamFaithful.lean#L185-L189) | §16 |
| [`Indexed.Realize.Faithful.casesOn`](../DFVS/RamFaithful.lean#L185-L189) | §16 |
| [`Indexed.Realize.Faithful.rec`](../DFVS/RamFaithful.lean#L185-L189) | §16 |
| [`Indexed.Realize.Faithful.recOn`](../DFVS/RamFaithful.lean#L185-L189) | §16 |
| [`Indexed.Realize.Faithful.masks`](../DFVS/RamFaithful.lean#L186) | §16 |
| [`Indexed.Realize.Faithful.cuts`](../DFVS/RamFaithful.lean#L187) | §16 |
| [`Indexed.Realize.Faithful.splits`](../DFVS/RamFaithful.lean#L189) | §16 |
| [`Indexed.Realize.faithful_exists`](../DFVS/RamFaithful.lean#L192-L196) · [statement](../DFVS/RamFaithful.lean#L192) · [proof](../DFVS/RamFaithful.lean#L193-L196) | [indexedsweep L187](indexedsweep.tex#L187), [indexedsweep L192](indexedsweep.tex#L192) |
| [`Indexed.Realize.traverse_correct`](../DFVS/RamFaithful.lean#L198-L217) · [statement](../DFVS/RamFaithful.lean#L198-L201) · [proof](../DFVS/RamFaithful.lean#L202-L217) | [indexedsweep L216](indexedsweep.tex#L216) |
| [`Indexed.Realize.run_correct`](../DFVS/RamFaithful.lean#L220-L248) · [statement](../DFVS/RamFaithful.lean#L220) · [proof](../DFVS/RamFaithful.lean#L221-L248) | [indexedsweep L187](indexedsweep.tex#L187), [indexedsweep L192](indexedsweep.tex#L192) |

### [RamWalkTime](../DFVS/RamWalkTime.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.parameter`](../DFVS/RamWalkTime.lean#L10-L12) · [statement](../DFVS/RamWalkTime.lean#L10) · [proof](../DFVS/RamWalkTime.lean#L11-L12) | §16 |
| [`Indexed.Data.nested_time`](../DFVS/RamWalkTime.lean#L15-L37) · [statement](../DFVS/RamWalkTime.lean#L15-L16) · [proof](../DFVS/RamWalkTime.lean#L17-L37) | §16 |
| [`Indexed.Data.bottom_time`](../DFVS/RamWalkTime.lean#L40-L56) · [statement](../DFVS/RamWalkTime.lean#L40-L41) · [proof](../DFVS/RamWalkTime.lean#L42-L56) | §16 |
| [`Indexed.Data.divideAt_time`](../DFVS/RamWalkTime.lean#L59-L74) · [statement](../DFVS/RamWalkTime.lean#L59-L60) · [proof](../DFVS/RamWalkTime.lean#L61-L74) | §16 |
| [`Indexed.Data.combine`](../DFVS/RamWalkTime.lean#L77-L83) (private) · [statement](../DFVS/RamWalkTime.lean#L77-L78) · [proof](../DFVS/RamWalkTime.lean#L79-L83) | §16 |
| [`Indexed.Data.traverse_time`](../DFVS/RamWalkTime.lean#L85-L133) · [statement](../DFVS/RamWalkTime.lean#L85-L88) · [proof](../DFVS/RamWalkTime.lean#L89-L133) | [indexedsweep L225](indexedsweep.tex#L225), [indexedsweep L231](indexedsweep.tex#L231) |
| [`Indexed.Data.run_time`](../DFVS/RamWalkTime.lean#L136-L152) · [statement](../DFVS/RamWalkTime.lean#L136-L137) · [proof](../DFVS/RamWalkTime.lean#L138-L152) | [indexedsweep L225](indexedsweep.tex#L225), [indexedsweep L231](indexedsweep.tex#L231) |

### [RamDisjoint](../DFVS/RamDisjoint.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.checkSet`](../DFVS/RamDisjoint.lean#L18-L22) | §16 |
| [`Indexed.Data.visit`](../DFVS/RamDisjoint.lean#L24-L30) | §16 |
| [`Indexed.Data.disjoint`](../DFVS/RamDisjoint.lean#L32-L34) | §16 |
| [`Indexed.Data.GoodSet`](../DFVS/RamDisjoint.lean#L36-L37) | §16 |
| [`Indexed.Data.Valid.checkSet`](../DFVS/RamDisjoint.lean#L40-L56) · [statement](../DFVS/RamDisjoint.lean#L40-L41) · [proof](../DFVS/RamDisjoint.lean#L42-L56) | §16 |
| [`Indexed.Data.checkSet_time`](../DFVS/RamDisjoint.lean#L58-L62) · [statement](../DFVS/RamDisjoint.lean#L58-L59) · [proof](../DFVS/RamDisjoint.lean#L60-L62) | §16 |
| [`Indexed.Data.proposal`](../DFVS/RamDisjoint.lean#L64-L65) | §16 |
| [`Indexed.Data.Valid.visit_time`](../DFVS/RamDisjoint.lean#L67-L84) · [statement](../DFVS/RamDisjoint.lean#L67-L69) · [proof](../DFVS/RamDisjoint.lean#L70-L84) | §16 |
| [`Indexed.Data.Valid.fold_spec`](../DFVS/RamDisjoint.lean#L86-L107) · [statement](../DFVS/RamDisjoint.lean#L86-L90) · [proof](../DFVS/RamDisjoint.lean#L91-L107) | [indexedsweep L272](indexedsweep.tex#L272) |
| [`Indexed.Data.Valid.disjoint_time`](../DFVS/RamDisjoint.lean#L109-L126) · [statement](../DFVS/RamDisjoint.lean#L109-L110) · [proof](../DFVS/RamDisjoint.lean#L111-L126) | [indexedsweep L253](indexedsweep.tex#L253), [indexedsweep L262](indexedsweep.tex#L262) |
| [`Indexed.Data.disjoint_spec`](../DFVS/RamDisjoint.lean#L128-L143) · [statement](../DFVS/RamDisjoint.lean#L128) · [proof](../DFVS/RamDisjoint.lean#L129-L143) | [indexedsweep L253](indexedsweep.tex#L253), [indexedsweep L262](indexedsweep.tex#L262) |

## [17. From the arc list to a minimum feedback vertex set](indexedsearch.tex)

### [RamRestoreBase](../DFVS/RamRestoreBase.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.DataDisjoint`](../DFVS/RamRestoreBase.lean#L9-L16) | [indexedsearch L20](indexedsearch.tex#L20) |

### [RamRestoreGuess](../DFVS/RamRestoreGuess.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.joinGuess`](../DFVS/RamRestoreGuess.lean#L16-L20) (private) | §17 |
| [`Indexed.Data.tryGuess`](../DFVS/RamRestoreGuess.lean#L22-L32) | [guessguard L56](guessguard.tex#L56), [indexedsearch L35](indexedsearch.tex#L35) |
| [`Indexed.Data.saveFirst`](../DFVS/RamRestoreGuess.lean#L34-L36) | [accumulator L42](accumulator.tex#L42), [guesses L26](guesses.tex#L26) |
| [`Indexed.Data.compressKnown`](../DFVS/RamRestoreGuess.lean#L38-L39) | [guesses L14](guesses.tex#L14), [guessinput L5](guessinput.tex#L5), [indexedsearch L35](indexedsearch.tex#L35), [reinsert L98](reinsert.tex#L98) |
| [`Indexed.Data.saved`](../DFVS/RamRestoreGuess.lean#L41-L45) (private) · [statement](../DFVS/RamRestoreGuess.lean#L41-L42) · [proof](../DFVS/RamRestoreGuess.lean#L43-L45) | §17 |
| [`Indexed.Data.saved_spec`](../DFVS/RamRestoreGuess.lean#L47-L67) (private) · [statement](../DFVS/RamRestoreGuess.lean#L47-L50) · [proof](../DFVS/RamRestoreGuess.lean#L51-L67) | [indexedsearch L72](indexedsearch.tex#L72) |
| [`Indexed.Data.reduced`](../DFVS/RamRestoreGuess.lean#L71-L74) (private) · [statement](../DFVS/RamRestoreGuess.lean#L71-L72) · [proof](../DFVS/RamRestoreGuess.lean#L73-L74) | §17 |
| [`Indexed.Data.validGuess`](../DFVS/RamRestoreGuess.lean#L76-L103) (private) · [statement](../DFVS/RamRestoreGuess.lean#L76-L78) · [proof](../DFVS/RamRestoreGuess.lean#L79-L103) | §17 |
| [`Indexed.Data.emptyGuess`](../DFVS/RamRestoreGuess.lean#L105-L121) (private) · [statement](../DFVS/RamRestoreGuess.lean#L105-L109) · [proof](../DFVS/RamRestoreGuess.lean#L110-L121) | §17 |
| [`Indexed.Data.Valid.compress_correct`](../DFVS/RamRestoreGuess.lean#L123-L140) · [statement](../DFVS/RamRestoreGuess.lean#L123-L125) · [proof](../DFVS/RamRestoreGuess.lean#L126-L140) | [indexedsearch L48](indexedsearch.tex#L48), [indexedsearch L54](indexedsearch.tex#L54) |
| [`Indexed.Data.guessFactor`](../DFVS/RamRestoreGuess.lean#L144) | §17 |
| [`Indexed.Data.guessFactor_pos`](../DFVS/RamRestoreGuess.lean#L146-L147) · [statement](../DFVS/RamRestoreGuess.lean#L146) · [proof](../DFVS/RamRestoreGuess.lean#L147) | §17 |
| [`Indexed.Data.exponent_le`](../DFVS/RamRestoreGuess.lean#L149-L155) (private) · [statement](../DFVS/RamRestoreGuess.lean#L149-L150) · [proof](../DFVS/RamRestoreGuess.lean#L151-L155) | §17 |
| [`Indexed.Data.join_time`](../DFVS/RamRestoreGuess.lean#L158-L160) (private) · [statement](../DFVS/RamRestoreGuess.lean#L158-L159) · [proof](../DFVS/RamRestoreGuess.lean#L160) | §17 |
| [`Indexed.Data.guess_time`](../DFVS/RamRestoreGuess.lean#L162-L186) (private) · [statement](../DFVS/RamRestoreGuess.lean#L162-L164) · [proof](../DFVS/RamRestoreGuess.lean#L165-L186) | [indexedsearch L87](indexedsearch.tex#L87) |
| [`Indexed.Data.roundFactor`](../DFVS/RamRestoreGuess.lean#L188) | §17 |
| [`Indexed.Data.roundFactor_pos`](../DFVS/RamRestoreGuess.lean#L190-L191) · [statement](../DFVS/RamRestoreGuess.lean#L190) · [proof](../DFVS/RamRestoreGuess.lean#L191) | §17 |
| [`Indexed.Data.Valid.compress_time`](../DFVS/RamRestoreGuess.lean#L193-L208) · [statement](../DFVS/RamRestoreGuess.lean#L193-L195) · [proof](../DFVS/RamRestoreGuess.lean#L196-L208) | [indexedsearch L48](indexedsearch.tex#L48), [indexedsearch L54](indexedsearch.tex#L54) |

### [RamRestore](../DFVS/RamRestore.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.restoreOne`](../DFVS/RamRestore.lean#L18-L22) | [isolate L101](isolate.tex#L101), [reinsert L94](reinsert.tex#L94) |
| [`Indexed.Data.restoreList`](../DFVS/RamRestore.lean#L24-L31) | [indexedsearch L97](indexedsearch.tex#L97), [isolate L5](isolate.tex#L5) |
| [`Indexed.Data.tryBudgets`](../DFVS/RamRestore.lean#L33-L39) | [indexedsearch L97](indexedsearch.tex#L97), [reinsert L90](reinsert.tex#L90) |
| [`Indexed.Data.restore`](../DFVS/RamRestore.lean#L41-L43) | [indexedsearch L109](indexedsearch.tex#L109), [isolate L3](isolate.tex#L3), [isolate L111](isolate.tex#L111), [reinsert L5](reinsert.tex#L5), [restoration L24](restoration.tex#L24) |
| [`Indexed.Data.result`](../DFVS/RamRestore.lean#L47) (private) | §17 |
| [`Indexed.Data.plus_vertex`](../DFVS/RamRestore.lean#L49-L52) (private) · [statement](../DFVS/RamRestore.lean#L49-L50) · [proof](../DFVS/RamRestore.lean#L51-L52) | §17 |
| [`Indexed.Data.Valid.restoreOne_correct`](../DFVS/RamRestore.lean#L54-L65) · [statement](../DFVS/RamRestore.lean#L54-L56) · [proof](../DFVS/RamRestore.lean#L57-L65) | §17 |
| [`Indexed.Data.tail_known`](../DFVS/RamRestore.lean#L67-L70) (private) · [statement](../DFVS/RamRestore.lean#L67-L68) · [proof](../DFVS/RamRestore.lean#L69-L70) | §17 |
| [`Indexed.Data.Valid.restoreList_correct`](../DFVS/RamRestore.lean#L72-L91) · [statement](../DFVS/RamRestore.lean#L72-L74) · [proof](../DFVS/RamRestore.lean#L75-L91) | [indexedsearch L128](indexedsearch.tex#L128) |
| [`Indexed.Data.Valid.tryBudgets_min`](../DFVS/RamRestore.lean#L93-L118) · [statement](../DFVS/RamRestore.lean#L93-L95) · [proof](../DFVS/RamRestore.lean#L96-L118) | [indexedsearch L131](indexedsearch.tex#L131) |
| [`Indexed.Data.one_time`](../DFVS/RamRestore.lean#L120-L133) (private) · [statement](../DFVS/RamRestore.lean#L120-L123) · [proof](../DFVS/RamRestore.lean#L124-L133) | §17 |
| [`Indexed.Data.list_time`](../DFVS/RamRestore.lean#L135-L163) (private) · [statement](../DFVS/RamRestore.lean#L135-L137) · [proof](../DFVS/RamRestore.lean#L138-L163) | §17 |
| [`Indexed.Data.budgets_time`](../DFVS/RamRestore.lean#L165-L186) (private) · [statement](../DFVS/RamRestore.lean#L165-L167) · [proof](../DFVS/RamRestore.lean#L168-L186) | [indexedsearch L139](indexedsearch.tex#L139) |
| [`Indexed.Data.factor_le`](../DFVS/RamRestore.lean#L188-L195) (private) · [statement](../DFVS/RamRestore.lean#L188-L189) · [proof](../DFVS/RamRestore.lean#L190-L195) | §17 |
| [`Indexed.Data.Valid.restore_spec`](../DFVS/RamRestore.lean#L199-L223) · [statement](../DFVS/RamRestore.lean#L199-L203) · [proof](../DFVS/RamRestore.lean#L204-L223) | [indexedsearch L107](indexedsearch.tex#L107), [indexedsearch L113](indexedsearch.tex#L113) |

### [RamInduce](../DFVS/RamInduce.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.keepVertex`](../DFVS/RamInduce.lean#L16-L17) | §17 |
| [`Indexed.Data.keepArc`](../DFVS/RamInduce.lean#L19-L22) | §17 |
| [`Indexed.Data.induce`](../DFVS/RamInduce.lean#L24-L27) | [indexedsearch L152](indexedsearch.tex#L152), [induce L25](induce.tex#L25) |
| [`Indexed.Data.induce_time`](../DFVS/RamInduce.lean#L29-L31) · [statement](../DFVS/RamInduce.lean#L29) · [proof](../DFVS/RamInduce.lean#L30-L31) | §17 |
| [`Indexed.Data.keepVertex_iff`](../DFVS/RamInduce.lean#L33-L41) (private) · [statement](../DFVS/RamInduce.lean#L33-L34) · [proof](../DFVS/RamInduce.lean#L35-L41) | §17 |
| [`Indexed.Data.keepArc_iff`](../DFVS/RamInduce.lean#L43-L51) (private) · [statement](../DFVS/RamInduce.lean#L43-L44) · [proof](../DFVS/RamInduce.lean#L45-L51) | §17 |
| [`Indexed.Data.induce_rel`](../DFVS/RamInduce.lean#L53-L56) · [statement](../DFVS/RamInduce.lean#L53-L54) · [proof](../DFVS/RamInduce.lean#L55-L56) | §17 |
| [`Indexed.Data.induce_graph`](../DFVS/RamInduce.lean#L58-L61) · [statement](../DFVS/RamInduce.lean#L58) · [proof](../DFVS/RamInduce.lean#L59-L61) | [indexedsearch L160](indexedsearch.tex#L160), [regiontest L27](regiontest.tex#L27) |
| [`Indexed.Data.Valid.induce`](../DFVS/RamInduce.lean#L63-L74) · [statement](../DFVS/RamInduce.lean#L63) · [proof](../DFVS/RamInduce.lean#L64-L74) | [indexedsearch L159](indexedsearch.tex#L159) |
| [`Indexed.Data.promote`](../DFVS/RamInduce.lean#L78-L79) | [indexedsearch L152](indexedsearch.tex#L152), [merge L54](merge.tex#L54) |
| [`Indexed.Data.promote_time`](../DFVS/RamInduce.lean#L81-L83) · [statement](../DFVS/RamInduce.lean#L81) · [proof](../DFVS/RamInduce.lean#L82-L83) | §17 |
| [`Indexed.Data.Valid.promote`](../DFVS/RamInduce.lean#L85-L99) · [statement](../DFVS/RamInduce.lean#L85-L86) · [proof](../DFVS/RamInduce.lean#L87-L99) | [indexedsearch L163](indexedsearch.tex#L163) |

### [RamSolveBound](../DFVS/RamSolveBound.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Subroutine`](../DFVS/RamSolveBound.lean#L9-L10) | §17 |
| [`Indexed.Subroutine.Spec`](../DFVS/RamSolveBound.lean#L12-L13) | [indexedsearch L20](indexedsearch.tex#L20) |
| [`Indexed.Budget.coefficient`](../DFVS/RamSolveBound.lean#L17-L18) | §17 |
| [`Indexed.Budget.cost`](../DFVS/RamSolveBound.lean#L20) | §17 |
| [`Indexed.Budget.covers`](../DFVS/RamSolveBound.lean#L24-L25) · [statement](../DFVS/RamSolveBound.lean#L24) · [proof](../DFVS/RamSolveBound.lean#L25) | §17 |
| [`Indexed.Budget.volume`](../DFVS/RamSolveBound.lean#L27-L28) · [statement](../DFVS/RamSolveBound.lean#L27) · [proof](../DFVS/RamSolveBound.lean#L28) | §17 |
| [`Indexed.Budget.doubles`](../DFVS/RamSolveBound.lean#L30-L37) · [statement](../DFVS/RamSolveBound.lean#L30) · [proof](../DFVS/RamSolveBound.lean#L31-L37) | §17 |
| [`Indexed.Budget.children`](../DFVS/RamSolveBound.lean#L39-L47) · [statement](../DFVS/RamSolveBound.lean#L39-L40) · [proof](../DFVS/RamSolveBound.lean#L41-L47) | [indexedsearch L239](indexedsearch.tex#L239) |
| [`Indexed.Budget.decrease`](../DFVS/RamSolveBound.lean#L49-L52) · [statement](../DFVS/RamSolveBound.lean#L49-L50) · [proof](../DFVS/RamSolveBound.lean#L51-L52) | §17 |
| [`Indexed.Budget.restore`](../DFVS/RamSolveBound.lean#L54-L60) · [statement](../DFVS/RamSolveBound.lean#L54-L55) · [proof](../DFVS/RamSolveBound.lean#L56-L60) | §17 |
| [`Indexed.Budget.merge`](../DFVS/RamSolveBound.lean#L62-L74) · [statement](../DFVS/RamSolveBound.lean#L62-L66) · [proof](../DFVS/RamSolveBound.lean#L67-L74) | §17 |
| [`Indexed.Budget.final`](../DFVS/RamSolveBound.lean#L76-L88) · [statement](../DFVS/RamSolveBound.lean#L76-L77) · [proof](../DFVS/RamSolveBound.lean#L78-L88) | [indexedsearch L254](indexedsearch.tex#L254) |
| [`Indexed.reassemble`](../DFVS/RamSolveBound.lean#L96-L114) · [statement](../DFVS/RamSolveBound.lean#L96-L101) · [proof](../DFVS/RamSolveBound.lean#L102-L114) | [indexedsearch L175](indexedsearch.tex#L175), [indexedsearch L182](indexedsearch.tex#L182) |
| [`Indexed.Data.Accept`](../DFVS/RamSolveBound.lean#L119-L120) | §17 |
| [`Indexed.Data.reject`](../DFVS/RamSolveBound.lean#L122-L123) · [statement](../DFVS/RamSolveBound.lean#L122) · [proof](../DFVS/RamSolveBound.lean#L123) | §17 |
| [`Indexed.Data.Accept.impossible`](../DFVS/RamSolveBound.lean#L125-L127) · [statement](../DFVS/RamSolveBound.lean#L125) · [proof](../DFVS/RamSolveBound.lean#L126-L127) | §17 |
| [`Indexed.Data.Accept.success`](../DFVS/RamSolveBound.lean#L129-L131) · [statement](../DFVS/RamSolveBound.lean#L129-L130) · [proof](../DFVS/RamSolveBound.lean#L131) | §17 |
| [`Indexed.Data.nil_spec`](../DFVS/RamSolveBound.lean#L133-L141) · [statement](../DFVS/RamSolveBound.lean#L133) · [proof](../DFVS/RamSolveBound.lean#L134-L141) | §17 |
| [`Indexed.Data.nil_iff`](../DFVS/RamSolveBound.lean#L143-L155) · [statement](../DFVS/RamSolveBound.lean#L143) · [proof](../DFVS/RamSolveBound.lean#L144-L155) | §17 |

### [RamSolveJoin](../DFVS/RamSolveJoin.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.join`](../DFVS/RamSolveJoin.lean#L14-L23) | [indexedsearch L178](indexedsearch.tex#L178), [recursion L59](recursion.tex#L59) |
| [`Indexed.Data.restore_pair`](../DFVS/RamSolveJoin.lean#L25-L36) (private) · [statement](../DFVS/RamSolveJoin.lean#L25-L30) · [proof](../DFVS/RamSolveJoin.lean#L31-L36) | §17 |
| [`Indexed.Data.Valid.join_spec`](../DFVS/RamSolveJoin.lean#L38-L65) · [statement](../DFVS/RamSolveJoin.lean#L38-L43) · [proof](../DFVS/RamSolveJoin.lean#L44-L65) | [indexedsearch L175](indexedsearch.tex#L175), [indexedsearch L182](indexedsearch.tex#L182) |

### [RamSolve](../DFVS/RamSolve.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Data.search`](../DFVS/RamSolve.lean#L17-L32) | [indexedsearch L201](indexedsearch.tex#L201) |
| [`Indexed.Data.solve`](../DFVS/RamSolve.lean#L40-L43) | [indexedsearch L201](indexedsearch.tex#L201) |
| [`Indexed.Data.search_spec`](../DFVS/RamSolve.lean#L45-L92) · [statement](../DFVS/RamSolve.lean#L45-L48) · [proof](../DFVS/RamSolve.lean#L49-L92) | [indexedsearch L212](indexedsearch.tex#L212), [indexedsearch L222](indexedsearch.tex#L222) |
| [`Indexed.Data.Valid.solve_spec`](../DFVS/RamSolve.lean#L94-L104) · [statement](../DFVS/RamSolve.lean#L94-L96) · [proof](../DFVS/RamSolve.lean#L97-L104) | [indexedsearch L212](indexedsearch.tex#L212), [indexedsearch L222](indexedsearch.tex#L222) |

### [RamSolveValid](../DFVS/RamSolveValid.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Code.certify`](../DFVS/RamSolveValid.lean#L20-L25) | §17 |
| [`Indexed.Code.certify_spec`](../DFVS/RamSolveValid.lean#L27-L43) · [statement](../DFVS/RamSolveValid.lean#L27-L28) · [proof](../DFVS/RamSolveValid.lean#L29-L43) | [indexedsearch L267](indexedsearch.tex#L267), [indexedsearch L274](indexedsearch.tex#L274), [recursion L119](recursion.tex#L119) |
| [`Indexed.Data.Valid.dictionary`](../DFVS/RamSolveValid.lean#L51-L53) | [indexedsearch L264](indexedsearch.tex#L264) |
| [`Indexed.Data.searchValid`](../DFVS/RamSolveValid.lean#L55-L70) | [recursion L8](recursion.tex#L8) |
| [`Indexed.Data.solveValid`](../DFVS/RamSolveValid.lean#L74-L78) | §17 |
| [`Indexed.Data.searchValid_eq`](../DFVS/RamSolveValid.lean#L80-L110) · [statement](../DFVS/RamSolveValid.lean#L80-L82) · [proof](../DFVS/RamSolveValid.lean#L83-L110) | [indexedsearch L289](indexedsearch.tex#L289) |
| [`Indexed.Data.solveValid_eq`](../DFVS/RamSolveValid.lean#L112-L118) · [statement](../DFVS/RamSolveValid.lean#L112-L114) · [proof](../DFVS/RamSolveValid.lean#L115-L118) | [indexedsearch L267](indexedsearch.tex#L267), [indexedsearch L274](indexedsearch.tex#L274) |
| [`Indexed.Data.Valid.solveValid_spec`](../DFVS/RamSolveValid.lean#L120-L125) · [statement](../DFVS/RamSolveValid.lean#L120-L123) · [proof](../DFVS/RamSolveValid.lean#L124-L125) | [indexedsearch L322](indexedsearch.tex#L322) |

### [RamEnd](../DFVS/RamEnd.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.oracleFree`](../DFVS/RamEnd.lean#L16) | [guessguard L56](guessguard.tex#L56), [restoration L9](restoration.tex#L9) |
| [`Indexed.oracleFree_spec`](../DFVS/RamEnd.lean#L18-L19) · [statement](../DFVS/RamEnd.lean#L18) · [proof](../DFVS/RamEnd.lean#L19) | [indexedsearch L318](indexedsearch.tex#L318) |
| [`Indexed.dfvs`](../DFVS/RamEnd.lean#L24-L26) | [guide L126](guide.tex#L126), [indexedsearch L296](indexedsearch.tex#L296), [words L284](words.tex#L284) |
| [`Indexed.relation`](../DFVS/RamEnd.lean#L28) | [indexedsearch L296](indexedsearch.tex#L296) |
| [`Indexed.bound`](../DFVS/RamEnd.lean#L30) | §17 |
| [`Indexed.dfvs_spec`](../DFVS/RamEnd.lean#L32-L59) · [statement](../DFVS/RamEnd.lean#L32-L34) · [proof](../DFVS/RamEnd.lean#L35-L59) | [indexedsearch L304](indexedsearch.tex#L304), [indexedsearch L315](indexedsearch.tex#L315) |
| [`Indexed.first_halt`](../DFVS/RamEnd.lean#L63-L74) · [statement](../DFVS/RamEnd.lean#L63-L69) · [proof](../DFVS/RamEnd.lean#L70-L74) | [indexedsearch L304](indexedsearch.tex#L304), [indexedsearch L315](indexedsearch.tex#L315) |
| [`Indexed.linear`](../DFVS/RamEnd.lean#L76-L82) · [statement](../DFVS/RamEnd.lean#L76-L77) · [proof](../DFVS/RamEnd.lean#L78-L82) | [indexedsearch L334](indexedsearch.tex#L334), [indexedsearch L339](indexedsearch.tex#L339) |

## [18. Words, addresses and the first halt](words.tex)

### [RamStack](../DFVS/RamStack.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Control.Word`](../DFVS/RamStack.lean#L17) | §18 |
| [`Indexed.Control.Frame.mk`](../DFVS/RamStack.lean#L19) | §18 |
| [`Indexed.Control.Frame.mk.noConfusion`](../DFVS/RamStack.lean#L19) | §18 |
| [`Indexed.Control.Frame`](../DFVS/RamStack.lean#L19-L22) | §18 |
| [`Indexed.Control.Frame.casesOn`](../DFVS/RamStack.lean#L19-L22) | §18 |
| [`Indexed.Control.Frame.noConfusion`](../DFVS/RamStack.lean#L19-L22) | §18 |
| [`Indexed.Control.Frame.rec`](../DFVS/RamStack.lean#L19-L22) | §18 |
| [`Indexed.Control.Frame.recOn`](../DFVS/RamStack.lean#L19-L22) | §18 |
| [`Indexed.Control.Frame.arg`](../DFVS/RamStack.lean#L20) | §18 |
| [`Indexed.Control.Frame.out`](../DFVS/RamStack.lean#L21) | §18 |
| [`Indexed.Control.Frame.jump`](../DFVS/RamStack.lean#L22) | §18 |
| [`Indexed.Control.Bank`](../DFVS/RamStack.lean#L24) | §18 |
| [`Indexed.Control.frame`](../DFVS/RamStack.lean#L27) | §18 |
| [`Indexed.Control.Stores`](../DFVS/RamStack.lean#L29-L31) | [words L179](words.tex#L179) |
| [`Indexed.Control.Stores.keep`](../DFVS/RamStack.lean#L33-L40) · [statement](../DFVS/RamStack.lean#L33-L34) · [proof](../DFVS/RamStack.lean#L35-L40) | [words L201](words.tex#L201) |
| [`Indexed.Control.Typed`](../DFVS/RamStack.lean#L42-L43) | §18 |
| [`Indexed.Control.Typed.base`](../DFVS/RamStack.lean#L45-L52) · [statement](../DFVS/RamStack.lean#L45-L46) · [proof](../DFVS/RamStack.lean#L47-L52) | §18 |
| [`Indexed.Control.Typed.prev`](../DFVS/RamStack.lean#L54-L65) · [statement](../DFVS/RamStack.lean#L54-L56) · [proof](../DFVS/RamStack.lean#L57-L65) | §18 |
| [`Indexed.Control.Typed.save`](../DFVS/RamStack.lean#L67-L71) · [statement](../DFVS/RamStack.lean#L67-L69) · [proof](../DFVS/RamStack.lean#L70-L71) | §18 |
| [`Indexed.Control.Machine`](../DFVS/RamStack.lean#L73-L76) | [words L179](words.tex#L179) |
| [`Indexed.Control.Machine.casesOn`](../DFVS/RamStack.lean#L73-L76) | §18 |
| [`Indexed.Control.Machine.ctorElim`](../DFVS/RamStack.lean#L73-L76) | §18 |
| [`Indexed.Control.Machine.noConfusion`](../DFVS/RamStack.lean#L73-L76) | §18 |
| [`Indexed.Control.Machine.rec`](../DFVS/RamStack.lean#L73-L76) | §18 |
| [`Indexed.Control.Machine.recOn`](../DFVS/RamStack.lean#L73-L76) | §18 |
| [`Indexed.Control.Machine.run`](../DFVS/RamStack.lean#L74) | §18 |
| [`Indexed.Control.Machine.run.elim`](../DFVS/RamStack.lean#L74) | §18 |
| [`Indexed.Control.Machine.run.noConfusion`](../DFVS/RamStack.lean#L74) | §18 |
| [`Indexed.Control.Machine.done`](../DFVS/RamStack.lean#L75) | §18 |
| [`Indexed.Control.Machine.done.elim`](../DFVS/RamStack.lean#L75) | §18 |
| [`Indexed.Control.Machine.done.noConfusion`](../DFVS/RamStack.lean#L75) | §18 |
| [`Indexed.Control.Machine.overflow`](../DFVS/RamStack.lean#L76) | §18 |
| [`Indexed.Control.Machine.overflow.elim`](../DFVS/RamStack.lean#L76) | §18 |
| [`Indexed.Control.start`](../DFVS/RamStack.lean#L78-L79) | §18 |
| [`Indexed.Control.pop`](../DFVS/RamStack.lean#L81-L83) | §18 |
| [`Indexed.Control.Last`](../DFVS/RamStack.lean#L87) | §18 |
| [`Indexed.Control.ones`](../DFVS/RamStack.lean#L89-L91) | §18 |
| [`Indexed.Control.tickAt`](../DFVS/RamStack.lean#L93-L106) | §18 |
| [`Indexed.Control.tick`](../DFVS/RamStack.lean#L109) | §18 |
| [`Indexed.Control.tickAt_eq`](../DFVS/RamStack.lean#L111-L116) · [statement](../DFVS/RamStack.lean#L111) · [proof](../DFVS/RamStack.lean#L112-L116) | §18 |
| [`Indexed.Control.Matches`](../DFVS/RamStack.lean#L118-L122) | §18 |
| [`Indexed.Control.Matches.casesOn`](../DFVS/RamStack.lean#L118-L122) | §18 |
| [`Indexed.Control.Matches.rec`](../DFVS/RamStack.lean#L118-L122) | §18 |
| [`Indexed.Control.Matches.recOn`](../DFVS/RamStack.lean#L118-L122) | §18 |
| [`Indexed.Control.Matches.run`](../DFVS/RamStack.lean#L119-L121) | §18 |
| [`Indexed.Control.Matches.done`](../DFVS/RamStack.lean#L122) | §18 |
| [`Indexed.Control.return_to`](../DFVS/RamStack.lean#L124-L129) (private) · [statement](../DFVS/RamStack.lean#L124-L127) · [proof](../DFVS/RamStack.lean#L128-L129) | §18 |
| [`Indexed.Control.Matches.advance`](../DFVS/RamStack.lean#L131-L152) · [statement](../DFVS/RamStack.lean#L131-L132) · [proof](../DFVS/RamStack.lean#L133-L152) | [words L188](words.tex#L188), [words L195](words.tex#L195) |
| [`Indexed.Control.simulate`](../DFVS/RamStack.lean#L154-L160) · [statement](../DFVS/RamStack.lean#L154-L155) · [proof](../DFVS/RamStack.lean#L156-L160) | §18 |
| [`Indexed.Control.first`](../DFVS/RamStack.lean#L162-L179) · [statement](../DFVS/RamStack.lean#L162-L165) · [proof](../DFVS/RamStack.lean#L166-L179) | [words L188](words.tex#L188), [words L195](words.tex#L195) |

### [RamAddress](../DFVS/RamAddress.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamAddress.stride`](../DFVS/RamAddress.lean#L22) | §18 |
| [`RamAddress.span`](../DFVS/RamAddress.lean#L25) | §18 |
| [`RamAddress.Addr`](../DFVS/RamAddress.lean#L27) | §18 |
| [`RamAddress.span_eq`](../DFVS/RamAddress.lean#L29-L30) · [statement](../DFVS/RamAddress.lean#L29) · [proof](../DFVS/RamAddress.lean#L30) | §18 |
| [`RamAddress.span_mono`](../DFVS/RamAddress.lean#L32-L35) · [statement](../DFVS/RamAddress.lean#L32) · [proof](../DFVS/RamAddress.lean#L33-L35) | §18 |
| [`RamAddress.widen`](../DFVS/RamAddress.lean#L38-L39) | §18 |
| [`RamAddress.widen_val`](../DFVS/RamAddress.lean#L41-L42) · [statement](../DFVS/RamAddress.lean#L41-L42) · [proof](../DFVS/RamAddress.lean#L42) | §18 |
| [`RamAddress.root`](../DFVS/RamAddress.lean#L44) | §18 |
| [`RamAddress.restrict`](../DFVS/RamAddress.lean#L47-L48) | §18 |
| [`RamAddress.restrict_apply`](../DFVS/RamAddress.lean#L50-L51) · [statement](../DFVS/RamAddress.lean#L50-L51) · [proof](../DFVS/RamAddress.lean#L51) | §18 |
| [`RamAddress.slot_lt`](../DFVS/RamAddress.lean#L53-L58) (private) · [statement](../DFVS/RamAddress.lean#L53-L54) · [proof](../DFVS/RamAddress.lean#L55-L58) | §18 |
| [`RamAddress.slot_eq`](../DFVS/RamAddress.lean#L60-L67) (private) · [statement](../DFVS/RamAddress.lean#L60-L61) · [proof](../DFVS/RamAddress.lean#L62-L67) | §18 |
| [`RamAddress.digit`](../DFVS/RamAddress.lean#L69-L73) | §18 |
| [`RamAddress.digits`](../DFVS/RamAddress.lean#L75-L82) | §18 |
| [`RamAddress.intermediate_bounds`](../DFVS/RamAddress.lean#L86-L96) · [statement](../DFVS/RamAddress.lean#L86-L89) · [proof](../DFVS/RamAddress.lean#L90-L96) | [words L44](words.tex#L44), [words L51](words.tex#L51) |
| [`RamAddress.Layout`](../DFVS/RamAddress.lean#L99) | §18 |
| [`RamAddress.Layout.single`](../DFVS/RamAddress.lean#L104-L106) | §18 |
| [`RamAddress.Layout.sum`](../DFVS/RamAddress.lean#L108-L118) | §18 |
| [`RamAddress.Layout.nullable`](../DFVS/RamAddress.lean#L120-L133) | §18 |
| [`RamAddress.Layout.place`](../DFVS/RamAddress.lean#L136-L143) | §18 |
| [`RamAddress.Layout.place_bounds`](../DFVS/RamAddress.lean#L145-L148) · [statement](../DFVS/RamAddress.lean#L145-L146) · [proof](../DFVS/RamAddress.lean#L147-L148) | §18 |
| [`RamAddress.vertex`](../DFVS/RamAddress.lean#L155) | §18 |
| [`RamAddress.pair`](../DFVS/RamAddress.lean#L157) | §18 |
| [`RamAddress.nodeLayout`](../DFVS/RamAddress.lean#L159-L161) | §18 |
| [`RamAddress.node`](../DFVS/RamAddress.lean#L163) | §18 |
| [`RamAddress.vertex_val`](../DFVS/RamAddress.lean#L165-L166) · [statement](../DFVS/RamAddress.lean#L165-L166) · [proof](../DFVS/RamAddress.lean#L166) | §18 |
| [`RamAddress.pair_val`](../DFVS/RamAddress.lean#L168-L169) · [statement](../DFVS/RamAddress.lean#L168-L169) · [proof](../DFVS/RamAddress.lean#L169) | §18 |
| [`RamAddress.source_val`](../DFVS/RamAddress.lean#L171) · [statement](../DFVS/RamAddress.lean#L171) · [proof](../DFVS/RamAddress.lean#L171) | §18 |
| [`RamAddress.sink_val`](../DFVS/RamAddress.lean#L172) · [statement](../DFVS/RamAddress.lean#L172) · [proof](../DFVS/RamAddress.lean#L172) | §18 |
| [`RamAddress.orig_val`](../DFVS/RamAddress.lean#L173-L174) · [statement](../DFVS/RamAddress.lean#L173-L174) · [proof](../DFVS/RamAddress.lean#L174) | §18 |
| [`RamAddress.gate_val`](../DFVS/RamAddress.lean#L175-L176) · [statement](../DFVS/RamAddress.lean#L175-L176) · [proof](../DFVS/RamAddress.lean#L176) | §18 |
| [`RamAddress.wireLayout`](../DFVS/RamAddress.lean#L182-L186) | §18 |
| [`RamAddress.wire`](../DFVS/RamAddress.lean#L188) | §18 |
| [`RamAddress.signed`](../DFVS/RamAddress.lean#L190-L194) (private) | §18 |
| [`RamAddress.dartLayout`](../DFVS/RamAddress.lean#L196-L197) | §18 |
| [`RamAddress.dart`](../DFVS/RamAddress.lean#L199) | §18 |
| [`RamAddress.Key`](../DFVS/RamAddress.lean#L202) | §18 |
| [`RamAddress.keyLayout`](../DFVS/RamAddress.lean#L204-L206) | §18 |
| [`RamAddress.key`](../DFVS/RamAddress.lean#L208) | [words L21](words.tex#L21), [words L54](words.tex#L54) |
| [`RamAddress.key_vertex`](../DFVS/RamAddress.lean#L210) · [statement](../DFVS/RamAddress.lean#L210) · [proof](../DFVS/RamAddress.lean#L210) | §18 |
| [`RamAddress.key_pair`](../DFVS/RamAddress.lean#L211) · [statement](../DFVS/RamAddress.lean#L211) · [proof](../DFVS/RamAddress.lean#L211) | §18 |
| [`RamAddress.key_node`](../DFVS/RamAddress.lean#L212-L213) · [statement](../DFVS/RamAddress.lean#L212-L213) · [proof](../DFVS/RamAddress.lean#L213) | §18 |
| [`RamAddress.key_wire`](../DFVS/RamAddress.lean#L214-L215) · [statement](../DFVS/RamAddress.lean#L214-L215) · [proof](../DFVS/RamAddress.lean#L215) | §18 |
| [`RamAddress.key_dart`](../DFVS/RamAddress.lean#L216-L217) · [statement](../DFVS/RamAddress.lean#L216-L217) · [proof](../DFVS/RamAddress.lean#L217) | §18 |
| [`RamAddress.key_bounds`](../DFVS/RamAddress.lean#L219-L221) · [statement](../DFVS/RamAddress.lean#L219-L220) · [proof](../DFVS/RamAddress.lean#L221) | [words L44](words.tex#L44), [words L51](words.tex#L51) |
| [`RamAddress.mark`](../DFVS/RamAddress.lean#L224-L228) | [words L21](words.tex#L21) |
| [`RamAddress.unmarked_val`](../DFVS/RamAddress.lean#L230-L232) · [statement](../DFVS/RamAddress.lean#L230) · [proof](../DFVS/RamAddress.lean#L231-L232) | §18 |
| [`RamAddress.marked_root_val`](../DFVS/RamAddress.lean#L234-L236) · [statement](../DFVS/RamAddress.lean#L234) · [proof](../DFVS/RamAddress.lean#L235-L236) | §18 |
| [`RamAddress.marked_dart`](../DFVS/RamAddress.lean#L238-L239) · [statement](../DFVS/RamAddress.lean#L238-L239) · [proof](../DFVS/RamAddress.lean#L239) | §18 |
| [`RamAddress.wire_source_val`](../DFVS/RamAddress.lean#L241-L242) · [statement](../DFVS/RamAddress.lean#L241-L242) · [proof](../DFVS/RamAddress.lean#L242) | §18 |
| [`RamAddress.wire_forbid_val`](../DFVS/RamAddress.lean#L243-L244) · [statement](../DFVS/RamAddress.lean#L243-L244) · [proof](../DFVS/RamAddress.lean#L244) | §18 |
| [`RamAddress.wire_arc_val`](../DFVS/RamAddress.lean#L245-L247) · [statement](../DFVS/RamAddress.lean#L245-L247) · [proof](../DFVS/RamAddress.lean#L247) | §18 |
| [`RamAddress.wire_gate_val`](../DFVS/RamAddress.lean#L248-L250) · [statement](../DFVS/RamAddress.lean#L248-L250) · [proof](../DFVS/RamAddress.lean#L250) | §18 |
| [`RamAddress.wire_terminal_val`](../DFVS/RamAddress.lean#L251-L253) · [statement](../DFVS/RamAddress.lean#L251-L253) · [proof](../DFVS/RamAddress.lean#L253) | §18 |
| [`RamAddress.dart_val`](../DFVS/RamAddress.lean#L255-L266) · [statement](../DFVS/RamAddress.lean#L255-L257) · [proof](../DFVS/RamAddress.lean#L258-L266) | §18 |
| [`RamAddress.vertex_restrict`](../DFVS/RamAddress.lean#L274-L275) · [statement](../DFVS/RamAddress.lean#L274-L275) · [proof](../DFVS/RamAddress.lean#L275) | §18 |
| [`RamAddress.pair_restrict`](../DFVS/RamAddress.lean#L277-L278) · [statement](../DFVS/RamAddress.lean#L277-L278) · [proof](../DFVS/RamAddress.lean#L278) | §18 |
| [`RamAddress.liftNode`](../DFVS/RamAddress.lean#L280-L281) | §18 |
| [`RamAddress.node_restrict`](../DFVS/RamAddress.lean#L283-L285) · [statement](../DFVS/RamAddress.lean#L283-L284) · [proof](../DFVS/RamAddress.lean#L285) | [words L60](words.tex#L60) |
| [`RamAddress.liftWire`](../DFVS/RamAddress.lean#L291-L298) | §18 |
| [`RamAddress.wire_restrict`](../DFVS/RamAddress.lean#L300-L302) · [statement](../DFVS/RamAddress.lean#L300-L301) · [proof](../DFVS/RamAddress.lean#L302) | [words L60](words.tex#L60) |
| [`RamAddress.dart_restrict`](../DFVS/RamAddress.lean#L304-L308) · [statement](../DFVS/RamAddress.lean#L304-L305) · [proof](../DFVS/RamAddress.lean#L306-L308) | [words L44](words.tex#L44), [words L51](words.tex#L51) |
| [`RamAddress.Bank`](../DFVS/RamAddress.lean#L317) | §18 |
| [`RamAddress.lookup`](../DFVS/RamAddress.lean#L319) | §18 |
| [`RamAddress.write`](../DFVS/RamAddress.lean#L321) | §18 |
| [`RamAddress.write_other`](../DFVS/RamAddress.lean#L323-L324) · [statement](../DFVS/RamAddress.lean#L323-L324) · [proof](../DFVS/RamAddress.lean#L324) | §18 |
| [`RamAddress.lookup_write`](../DFVS/RamAddress.lean#L327-L333) · [statement](../DFVS/RamAddress.lean#L327-L328) · [proof](../DFVS/RamAddress.lean#L329-L333) | [words L64](words.tex#L64), [words L72](words.tex#L72) |
| [`RamAddress.bank_write`](../DFVS/RamAddress.lean#L336-L342) · [statement](../DFVS/RamAddress.lean#L336-L338) · [proof](../DFVS/RamAddress.lean#L339-L342) | §18 |
| [`RamAddress.lookup_global`](../DFVS/RamAddress.lean#L344-L347) · [statement](../DFVS/RamAddress.lean#L344-L346) · [proof](../DFVS/RamAddress.lean#L347) | §18 |
| [`RamAddress.lookup_separate`](../DFVS/RamAddress.lean#L350-L353) · [statement](../DFVS/RamAddress.lean#L350-L352) · [proof](../DFVS/RamAddress.lean#L353) | §18 |
| [`RamAddress.Represents`](../DFVS/RamAddress.lean#L357-L358) | §18 |
| [`RamAddress.Represents.read_iff`](../DFVS/RamAddress.lean#L363-L365) · [statement](../DFVS/RamAddress.lean#L363-L364) · [proof](../DFVS/RamAddress.lean#L365) | §18 |
| [`RamAddress.Represents.store`](../DFVS/RamAddress.lean#L367-L373) · [statement](../DFVS/RamAddress.lean#L367-L368) · [proof](../DFVS/RamAddress.lean#L369-L373) | [words L79](words.tex#L79) |
| [`RamAddress.tabulate`](../DFVS/RamAddress.lean#L378-L379) | §18 |
| [`RamAddress.tabulate_time`](../DFVS/RamAddress.lean#L381-L382) · [statement](../DFVS/RamAddress.lean#L381-L382) · [proof](../DFVS/RamAddress.lean#L382) | §18 |
| [`RamAddress.tabulate_lookup`](../DFVS/RamAddress.lean#L384-L395) · [statement](../DFVS/RamAddress.lean#L384-L385) · [proof](../DFVS/RamAddress.lean#L386-L395) | §18 |
| [`RamAddress.tabulate_outside`](../DFVS/RamAddress.lean#L397-L404) · [statement](../DFVS/RamAddress.lean#L397-L398) · [proof](../DFVS/RamAddress.lean#L399-L404) | §18 |
| [`RamAddress.tabulate_represents`](../DFVS/RamAddress.lean#L406-L409) · [statement](../DFVS/RamAddress.lean#L406-L408) · [proof](../DFVS/RamAddress.lean#L409) | §18 |
| [`RamAddress.touch`](../DFVS/RamAddress.lean#L413-L417) | §18 |
| [`RamAddress.scan_refines`](../DFVS/RamAddress.lean#L419-L432) · [statement](../DFVS/RamAddress.lean#L419-L423) · [proof](../DFVS/RamAddress.lean#L424-L432) | [words L64](words.tex#L64), [words L72](words.tex#L72) |
| [`RamAddress.bit`](../DFVS/RamAddress.lean#L437-L442) | §18 |
| [`RamAddress.read_mask`](../DFVS/RamAddress.lean#L444-L447) · [statement](../DFVS/RamAddress.lean#L444-L446) · [proof](../DFVS/RamAddress.lean#L447) | §18 |
| [`RamAddress.tab_refines`](../DFVS/RamAddress.lean#L449-L454) · [statement](../DFVS/RamAddress.lean#L449-L452) · [proof](../DFVS/RamAddress.lean#L453-L454) | §18 |
| [`RamAddress.materialize_refines`](../DFVS/RamAddress.lean#L456-L460) · [statement](../DFVS/RamAddress.lean#L456-L459) · [proof](../DFVS/RamAddress.lean#L460) | [words L64](words.tex#L64), [words L72](words.tex#L72) |

### [RamAddressLoad](../DFVS/RamAddressLoad.lean)

| Lean declaration | Manuscript |
|---|---|
| [`RamAddress.Scratch`](../DFVS/RamAddressLoad.lean#L15) | §18 |
| [`RamAddress.test`](../DFVS/RamAddressLoad.lean#L17) | §18 |
| [`RamAddress.test_write`](../DFVS/RamAddressLoad.lean#L19-L21) · [statement](../DFVS/RamAddressLoad.lean#L19-L20) · [proof](../DFVS/RamAddressLoad.lean#L21) | §18 |
| [`RamAddress.test_other`](../DFVS/RamAddressLoad.lean#L23-L26) · [statement](../DFVS/RamAddressLoad.lean#L23-L24) · [proof](../DFVS/RamAddressLoad.lean#L25-L26) | §18 |
| [`RamAddress.clear`](../DFVS/RamAddressLoad.lean#L28) (private) | §18 |
| [`RamAddress.emit`](../DFVS/RamAddressLoad.lean#L30-L31) (private) | §18 |
| [`RamAddress.dedup`](../DFVS/RamAddressLoad.lean#L33-L35) | §18 |
| [`RamAddress.dedup_time`](../DFVS/RamAddressLoad.lean#L37-L40) · [statement](../DFVS/RamAddressLoad.lean#L37-L38) · [proof](../DFVS/RamAddressLoad.lean#L39-L40) | §18 |
| [`RamAddress.dedup_outside`](../DFVS/RamAddressLoad.lean#L42-L60) · [statement](../DFVS/RamAddressLoad.lean#L42-L43) · [proof](../DFVS/RamAddressLoad.lean#L44-L60) | §18 |
| [`RamAddress.clear_test`](../DFVS/RamAddressLoad.lean#L62-L73) (private) · [statement](../DFVS/RamAddressLoad.lean#L62-L64) · [proof](../DFVS/RamAddressLoad.lean#L65-L73) | §18 |
| [`RamAddress.step`](../DFVS/RamAddressLoad.lean#L77-L78) (private) | §18 |
| [`RamAddress.emit_refines`](../DFVS/RamAddressLoad.lean#L80-L95) (private) · [statement](../DFVS/RamAddressLoad.lean#L80-L82) · [proof](../DFVS/RamAddressLoad.lean#L83-L95) | §18 |
| [`RamAddress.zero_clear`](../DFVS/RamAddressLoad.lean#L97-L105) (private) · [statement](../DFVS/RamAddressLoad.lean#L97-L98) · [proof](../DFVS/RamAddressLoad.lean#L99-L105) | §18 |
| [`RamAddress.dedup_load`](../DFVS/RamAddressLoad.lean#L109-L116) · [statement](../DFVS/RamAddressLoad.lean#L109-L110) · [proof](../DFVS/RamAddressLoad.lean#L111-L116) | [words L217](words.tex#L217), [words L224](words.tex#L224) |

### [RamArena](../DFVS/RamArena.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Size.mk`](../DFVS/RamArena.lean#L16) | §18 |
| [`Indexed.Size.mk.noConfusion`](../DFVS/RamArena.lean#L16) | §18 |
| [`Indexed.Size`](../DFVS/RamArena.lean#L16-L19) | §18 |
| [`Indexed.Size.casesOn`](../DFVS/RamArena.lean#L16-L19) | §18 |
| [`Indexed.Size.noConfusion`](../DFVS/RamArena.lean#L16-L19) | §18 |
| [`Indexed.Size.rec`](../DFVS/RamArena.lean#L16-L19) | §18 |
| [`Indexed.Size.recOn`](../DFVS/RamArena.lean#L16-L19) | §18 |
| [`Indexed.Size.n`](../DFVS/RamArena.lean#L17) | §18 |
| [`Indexed.Size.m`](../DFVS/RamArena.lean#L18) | §18 |
| [`Indexed.Size.k`](../DFVS/RamArena.lean#L19) | §18 |
| [`Indexed.Size.volume`](../DFVS/RamArena.lean#L24) | §18 |
| [`Indexed.Size.exponent`](../DFVS/RamArena.lean#L25) | §18 |
| [`Indexed.Size.limit`](../DFVS/RamArena.lean#L26) | §18 |
| [`Indexed.Size.stride`](../DFVS/RamArena.lean#L27) | [words L86](words.tex#L86) |
| [`Indexed.Size.bits`](../DFVS/RamArena.lean#L28) | §18 |
| [`Indexed.Size.volume_pos`](../DFVS/RamArena.lean#L30) · [statement](../DFVS/RamArena.lean#L30) · [proof](../DFVS/RamArena.lean#L30) | §18 |
| [`Indexed.Size.limit_eq`](../DFVS/RamArena.lean#L31) · [statement](../DFVS/RamArena.lean#L31) · [proof](../DFVS/RamArena.lean#L31) | §18 |
| [`Indexed.Size.volume_fit`](../DFVS/RamArena.lean#L33-L34) · [statement](../DFVS/RamArena.lean#L33) · [proof](../DFVS/RamArena.lean#L34) | §18 |
| [`Indexed.Size.stride_fit`](../DFVS/RamArena.lean#L36-L47) · [statement](../DFVS/RamArena.lean#L36) · [proof](../DFVS/RamArena.lean#L37-L47) | §18 |
| [`Indexed.Size.limit_fit`](../DFVS/RamArena.lean#L49-L51) · [statement](../DFVS/RamArena.lean#L49) · [proof](../DFVS/RamArena.lean#L50-L51) | §18 |
| [`Indexed.Size.room`](../DFVS/RamArena.lean#L53-L60) · [statement](../DFVS/RamArena.lean#L53) · [proof](../DFVS/RamArena.lean#L54-L60) | [stack L130](stack.tex#L130), [words L100](words.tex#L100), [words L106](words.tex#L106) |
| [`Indexed.Size.clock_fit`](../DFVS/RamArena.lean#L62-L63) · [statement](../DFVS/RamArena.lean#L62) · [proof](../DFVS/RamArena.lean#L62-L63) | [words L267](words.tex#L267) |
| [`Indexed.Size.offset_fit`](../DFVS/RamArena.lean#L65-L66) · [statement](../DFVS/RamArena.lean#L65) · [proof](../DFVS/RamArena.lean#L65-L66) | §18 |
| [`Indexed.Size.Cell`](../DFVS/RamArena.lean#L69) | §18 |
| [`Indexed.Size.combine`](../DFVS/RamArena.lean#L71-L75) (private) | §18 |
| [`Indexed.Size.combine_inj`](../DFVS/RamArena.lean#L77-L90) (private) · [statement](../DFVS/RamArena.lean#L77-L78) · [proof](../DFVS/RamArena.lean#L79-L90) | §18 |
| [`Indexed.Size.address`](../DFVS/RamArena.lean#L92-L93) | [words L86](words.tex#L86) |
| [`Indexed.Size.address_eq`](../DFVS/RamArena.lean#L95-L96) · [statement](../DFVS/RamArena.lean#L95-L96) · [proof](../DFVS/RamArena.lean#L96) | §18 |
| [`Indexed.Size.pack_inj`](../DFVS/RamArena.lean#L98-L106) (private) · [statement](../DFVS/RamArena.lean#L98-L100) · [proof](../DFVS/RamArena.lean#L101-L106) | §18 |
| [`Indexed.Size.separate`](../DFVS/RamArena.lean#L108) · [statement](../DFVS/RamArena.lean#L108) · [proof](../DFVS/RamArena.lean#L108) | [words L100](words.tex#L100), [words L106](words.tex#L106) |
| [`Indexed.Size.write`](../DFVS/RamArena.lean#L110-L115) · [statement](../DFVS/RamArena.lean#L110-L111) · [proof](../DFVS/RamArena.lean#L112-L115) | §18 |

### [RamRegisters](../DFVS/RamRegisters.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Size.Holds`](../DFVS/RamRegisters.lean#L20) | §18 |
| [`Indexed.Size.Holds.down`](../DFVS/RamRegisters.lean#L22) · [statement](../DFVS/RamRegisters.lean#L22) · [proof](../DFVS/RamRegisters.lean#L22) | §18 |
| [`Indexed.Size.holds_small`](../DFVS/RamRegisters.lean#L24-L28) · [statement](../DFVS/RamRegisters.lean#L24) · [proof](../DFVS/RamRegisters.lean#L25-L28) | §18 |
| [`Indexed.Size.Scope.mk`](../DFVS/RamRegisters.lean#L30) | §18 |
| [`Indexed.Size.Scope`](../DFVS/RamRegisters.lean#L30-L33) | [words L121](words.tex#L121) |
| [`Indexed.Size.Scope.casesOn`](../DFVS/RamRegisters.lean#L30-L33) | §18 |
| [`Indexed.Size.Scope.rec`](../DFVS/RamRegisters.lean#L30-L33) | §18 |
| [`Indexed.Size.Scope.recOn`](../DFVS/RamRegisters.lean#L30-L33) | §18 |
| [`Indexed.Size.Scope.data`](../DFVS/RamRegisters.lean#L31) | §18 |
| [`Indexed.Size.Scope.space`](../DFVS/RamRegisters.lean#L32) | §18 |
| [`Indexed.Size.Scope.budget`](../DFVS/RamRegisters.lean#L33) | §18 |
| [`Indexed.Size.root`](../DFVS/RamRegisters.lean#L35-L37) · [statement](../DFVS/RamRegisters.lean#L35-L36) · [proof](../DFVS/RamRegisters.lean#L37) | §18 |
| [`Indexed.Size.Scope.fuel`](../DFVS/RamRegisters.lean#L39-L40) · [statement](../DFVS/RamRegisters.lean#L39) · [proof](../DFVS/RamRegisters.lean#L40) | §18 |
| [`Indexed.Size.Scope.restrict`](../DFVS/RamRegisters.lean#L42-L44) · [statement](../DFVS/RamRegisters.lean#L42-L43) · [proof](../DFVS/RamRegisters.lean#L44) | [words L137](words.tex#L137) |
| [`Indexed.Size.Parameters.mk`](../DFVS/RamRegisters.lean#L46) | §18 |
| [`Indexed.Size.Parameters`](../DFVS/RamRegisters.lean#L46-L48) | [words L121](words.tex#L121) |
| [`Indexed.Size.Parameters.casesOn`](../DFVS/RamRegisters.lean#L46-L48) | §18 |
| [`Indexed.Size.Parameters.rec`](../DFVS/RamRegisters.lean#L46-L48) | §18 |
| [`Indexed.Size.Parameters.recOn`](../DFVS/RamRegisters.lean#L46-L48) | §18 |
| [`Indexed.Size.Parameters.height`](../DFVS/RamRegisters.lean#L47) | §18 |
| [`Indexed.Size.Parameters.budget`](../DFVS/RamRegisters.lean#L48) | §18 |
| [`Indexed.Size.Scope.child`](../DFVS/RamRegisters.lean#L52-L57) · [statement](../DFVS/RamRegisters.lean#L52-L54) · [proof](../DFVS/RamRegisters.lean#L55-L57) | [words L128](words.tex#L128), [words L133](words.tex#L133) |
| [`Indexed.Size.Scope.guess`](../DFVS/RamRegisters.lean#L61-L75) · [statement](../DFVS/RamRegisters.lean#L61-L68) · [proof](../DFVS/RamRegisters.lean#L69-L75) | [words L128](words.tex#L128), [words L133](words.tex#L133) |
| [`Indexed.Size.Parameters.fits`](../DFVS/RamRegisters.lean#L77-L79) · [statement](../DFVS/RamRegisters.lean#L77-L78) · [proof](../DFVS/RamRegisters.lean#L78-L79) | §18 |
| [`Indexed.Size.Parameters.radix`](../DFVS/RamRegisters.lean#L81-L87) · [statement](../DFVS/RamRegisters.lean#L81-L82) · [proof](../DFVS/RamRegisters.lean#L83-L87) | §18 |
| [`Indexed.Size.Parameters.fields`](../DFVS/RamRegisters.lean#L89-L106) · [statement](../DFVS/RamRegisters.lean#L89-L93) · [proof](../DFVS/RamRegisters.lean#L94-L106) | [words L146](words.tex#L146), [words L152](words.tex#L152) |
| [`Indexed.Size.Scope.flow_width`](../DFVS/RamRegisters.lean#L110-L114) · [statement](../DFVS/RamRegisters.lean#L110-L111) · [proof](../DFVS/RamRegisters.lean#L112-L114) | §18 |
| [`Indexed.Size.Scope.flow`](../DFVS/RamRegisters.lean#L116-L128) · [statement](../DFVS/RamRegisters.lean#L116-L121) · [proof](../DFVS/RamRegisters.lean#L122-L128) | [words L146](words.tex#L146), [words L152](words.tex#L152) |
| [`Indexed.Size.Scope.dimensions`](../DFVS/RamRegisters.lean#L131-L144) · [statement](../DFVS/RamRegisters.lean#L131-L134) · [proof](../DFVS/RamRegisters.lean#L135-L144) | §18 |
| [`Indexed.Size.Scope.walk`](../DFVS/RamRegisters.lean#L146-L154) · [statement](../DFVS/RamRegisters.lean#L146-L147) · [proof](../DFVS/RamRegisters.lean#L148-L154) | §18 |
| [`Indexed.Size.Parameters.path`](../DFVS/RamRegisters.lean#L156-L165) · [statement](../DFVS/RamRegisters.lean#L156-L160) · [proof](../DFVS/RamRegisters.lean#L161-L165) | [words L146](words.tex#L146), [words L152](words.tex#L152) |

### [RamWord](../DFVS/RamWord.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Size.span_le`](../DFVS/RamWord.lean#L17-L19) · [statement](../DFVS/RamWord.lean#L17) · [proof](../DFVS/RamWord.lean#L18-L19) | §18 |
| [`Indexed.Size.bitwidth`](../DFVS/RamWord.lean#L21-L24) · [statement](../DFVS/RamWord.lean#L21-L22) · [proof](../DFVS/RamWord.lean#L23-L24) | §18 |
| [`Indexed.Size.place`](../DFVS/RamWord.lean#L26-L27) | §18 |
| [`Indexed.Size.place_inj`](../DFVS/RamWord.lean#L29-L33) · [statement](../DFVS/RamWord.lean#L29-L30) · [proof](../DFVS/RamWord.lean#L31-L33) | §18 |
| [`Indexed.Size.read_write`](../DFVS/RamWord.lean#L35-L46) · [statement](../DFVS/RamWord.lean#L35-L38) · [proof](../DFVS/RamWord.lean#L39-L46) | [words L100](words.tex#L100), [words L106](words.tex#L106) |
| [`Indexed.WordRAM.State`](../DFVS/RamWord.lean#L54) | §18 |
| [`Indexed.WordRAM.boot`](../DFVS/RamWord.lean#L56-L57) | [limbs L121](limbs.tex#L121), [words L311](words.tex#L311) |
| [`Indexed.WordRAM.stepAt`](../DFVS/RamWord.lean#L59-L64) | §18 |
| [`Indexed.WordRAM.step`](../DFVS/RamWord.lean#L66) | §18 |
| [`Indexed.WordRAM.stepAt_eq`](../DFVS/RamWord.lean#L68-L73) · [statement](../DFVS/RamWord.lean#L68) · [proof](../DFVS/RamWord.lean#L69-L73) | [words L209](words.tex#L209) |
| [`Indexed.WordRAM.run`](../DFVS/RamWord.lean#L75-L83) · [statement](../DFVS/RamWord.lean#L75-L76) · [proof](../DFVS/RamWord.lean#L77-L83) | [limbs L137](limbs.tex#L137) |
| [`Indexed.WordRAM.exact_run`](../DFVS/RamWord.lean#L85-L94) · [statement](../DFVS/RamWord.lean#L85-L88) · [proof](../DFVS/RamWord.lean#L89-L94) | [words L188](words.tex#L188), [words L195](words.tex#L195) |
| [`Indexed.WordRAM.emptyBank`](../DFVS/RamWord.lean#L100) | §18 |
| [`Indexed.WordRAM.startDFVS`](../DFVS/RamWord.lean#L102) | §18 |
| [`Indexed.WordRAM.solver`](../DFVS/RamWord.lean#L107-L124) · [statement](../DFVS/RamWord.lean#L107-L118) · [proof](../DFVS/RamWord.lean#L119-L124) | [guide L128](guide.tex#L128) |

### [RamPhysical](../DFVS/RamPhysical.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.WordRAM.input`](../DFVS/RamPhysical.lean#L17-L20) | §18 |
| [`Indexed.WordRAM.input_eq`](../DFVS/RamPhysical.lean#L22-L24) · [statement](../DFVS/RamPhysical.lean#L22) · [proof](../DFVS/RamPhysical.lean#L23-L24) | [words L217](words.tex#L217), [words L224](words.tex#L224) |
| [`Indexed.WordRAM.input_time`](../DFVS/RamPhysical.lean#L26-L28) · [statement](../DFVS/RamPhysical.lean#L26) · [proof](../DFVS/RamPhysical.lean#L27-L28) | [words L229](words.tex#L229) |
| [`Indexed.WordRAM.fetch`](../DFVS/RamPhysical.lean#L30) | [words L234](words.tex#L234) |
| [`Indexed.WordRAM.output`](../DFVS/RamPhysical.lean#L32-L36) | §18 |
| [`Indexed.WordRAM.output_spec`](../DFVS/RamPhysical.lean#L38-L51) · [statement](../DFVS/RamPhysical.lean#L38-L39) · [proof](../DFVS/RamPhysical.lean#L40-L51) | [words L217](words.tex#L217), [words L224](words.tex#L224) |
| [`Indexed.WordRAM.execute`](../DFVS/RamPhysical.lean#L54-L58) | [guide L124](guide.tex#L124), [words L241](words.tex#L241) |
| [`Indexed.WordRAM.execute_spec`](../DFVS/RamPhysical.lean#L60-L91) · [statement](../DFVS/RamPhysical.lean#L60-L63) · [proof](../DFVS/RamPhysical.lean#L64-L91) | [words L239](words.tex#L239), [words L256](words.tex#L256) |
| [`Indexed.WordRAM.physical`](../DFVS/RamPhysical.lean#L96-L121) · [statement](../DFVS/RamPhysical.lean#L96-L109) · [proof](../DFVS/RamPhysical.lean#L110-L121) | [guide L125](guide.tex#L125), [words L239](words.tex#L239), [words L256](words.tex#L256) |

### [RamDriver](../DFVS/RamDriver.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.WordRAM.dispatch`](../DFVS/RamDriver.lean#L14-L19) | [words L276](words.tex#L276) |
| [`Indexed.WordRAM.dispatch_first`](../DFVS/RamDriver.lean#L21-L47) · [statement](../DFVS/RamDriver.lean#L21-L24) · [proof](../DFVS/RamDriver.lean#L25-L47) | [words L295](words.tex#L295) |
| [`Indexed.WordRAM.dispatch_exact`](../DFVS/RamDriver.lean#L49-L56) · [statement](../DFVS/RamDriver.lean#L49-L51) · [proof](../DFVS/RamDriver.lean#L52-L56) | [words L283](words.tex#L283), [words L290](words.tex#L290) |
| [`Indexed.WordRAM.result`](../DFVS/RamDriver.lean#L60-L64) | §18 |
| [`Indexed.WordRAM.runWith`](../DFVS/RamDriver.lean#L66-L67) | §18 |
| [`Indexed.WordRAM.runWith_eq`](../DFVS/RamDriver.lean#L69-L78) · [statement](../DFVS/RamDriver.lean#L69-L70) · [proof](../DFVS/RamDriver.lean#L71-L78) | [words L298](words.tex#L298) |
| [`Indexed.WordRAM.solve`](../DFVS/RamDriver.lean#L82-L87) | [guide L124](guide.tex#L124), [words L276](words.tex#L276), [words L309](words.tex#L309) |
| [`Indexed.WordRAM.solve_spec`](../DFVS/RamDriver.lean#L89-L93) · [statement](../DFVS/RamDriver.lean#L89-L91) · [proof](../DFVS/RamDriver.lean#L92-L93) | [words L283](words.tex#L283), [words L290](words.tex#L290) |
| [`Indexed.WordRAM.output_time`](../DFVS/RamDriver.lean#L95-L98) (private) · [statement](../DFVS/RamDriver.lean#L95-L97) · [proof](../DFVS/RamDriver.lean#L98) | §18 |
| [`Indexed.WordRAM.execute_eq`](../DFVS/RamDriver.lean#L102-L130) · [statement](../DFVS/RamDriver.lean#L102-L106) · [proof](../DFVS/RamDriver.lean#L107-L130) | [words L283](words.tex#L283), [words L290](words.tex#L290) |

## [19. An array stack, source buckets and a certificate vector](arrays.tex)

### [RamArrayStack](../DFVS/RamArrayStack.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.ArrayStack.encode`](../DFVS/RamArrayStack.lean#L21-L23) | [arrays L19](arrays.tex#L19) |
| [`Indexed.ArrayStack.Typed`](../DFVS/RamArrayStack.lean#L25-L26) | §19 |
| [`Indexed.ArrayStack.Typed.base`](../DFVS/RamArrayStack.lean#L30-L34) · [statement](../DFVS/RamArrayStack.lean#L30) · [proof](../DFVS/RamArrayStack.lean#L31-L34) | §19 |
| [`Indexed.ArrayStack.Typed.save`](../DFVS/RamArrayStack.lean#L36-L39) · [statement](../DFVS/RamArrayStack.lean#L36-L37) · [proof](../DFVS/RamArrayStack.lean#L38-L39) | §19 |
| [`Indexed.ArrayStack.top`](../DFVS/RamArrayStack.lean#L41-L42) | §19 |
| [`Indexed.ArrayStack.top_push`](../DFVS/RamArrayStack.lean#L44-L45) · [statement](../DFVS/RamArrayStack.lean#L44-L45) · [proof](../DFVS/RamArrayStack.lean#L45) | §19 |
| [`Indexed.ArrayStack.Typed.prev`](../DFVS/RamArrayStack.lean#L47-L54) · [statement](../DFVS/RamArrayStack.lean#L47-L48) · [proof](../DFVS/RamArrayStack.lean#L49-L54) | [arrays L65](arrays.tex#L65) |
| [`Indexed.ArrayStack.Machine`](../DFVS/RamArrayStack.lean#L56-L60) | §19 |
| [`Indexed.ArrayStack.Machine.casesOn`](../DFVS/RamArrayStack.lean#L56-L60) | §19 |
| [`Indexed.ArrayStack.Machine.ctorElim`](../DFVS/RamArrayStack.lean#L56-L60) | §19 |
| [`Indexed.ArrayStack.Machine.noConfusion`](../DFVS/RamArrayStack.lean#L56-L60) | §19 |
| [`Indexed.ArrayStack.Machine.rec`](../DFVS/RamArrayStack.lean#L56-L60) | §19 |
| [`Indexed.ArrayStack.Machine.recOn`](../DFVS/RamArrayStack.lean#L56-L60) | §19 |
| [`Indexed.ArrayStack.Machine.run`](../DFVS/RamArrayStack.lean#L57-L58) | §19 |
| [`Indexed.ArrayStack.Machine.run.elim`](../DFVS/RamArrayStack.lean#L57-L58) | §19 |
| [`Indexed.ArrayStack.Machine.run.noConfusion`](../DFVS/RamArrayStack.lean#L57-L58) | §19 |
| [`Indexed.ArrayStack.Machine.done`](../DFVS/RamArrayStack.lean#L59) | §19 |
| [`Indexed.ArrayStack.Machine.done.elim`](../DFVS/RamArrayStack.lean#L59) | §19 |
| [`Indexed.ArrayStack.Machine.done.noConfusion`](../DFVS/RamArrayStack.lean#L59) | §19 |
| [`Indexed.ArrayStack.Machine.overflow`](../DFVS/RamArrayStack.lean#L60) | §19 |
| [`Indexed.ArrayStack.Machine.overflow.elim`](../DFVS/RamArrayStack.lean#L60) | §19 |
| [`Indexed.ArrayStack.start`](../DFVS/RamArrayStack.lean#L62-L63) | §19 |
| [`Indexed.ArrayStack.sp`](../DFVS/RamArrayStack.lean#L66-L68) | §19 |
| [`Indexed.ArrayStack.resumeAt`](../DFVS/RamArrayStack.lean#L70-L72) | §19 |
| [`Indexed.ArrayStack.tickAt`](../DFVS/RamArrayStack.lean#L76-L89) | [arrays L19](arrays.tex#L19) |
| [`Indexed.ArrayStack.live`](../DFVS/RamArrayStack.lean#L91-L93) | §19 |
| [`Indexed.ArrayStack.Matches`](../DFVS/RamArrayStack.lean#L95-L98) | §19 |
| [`Indexed.ArrayStack.Matches.casesOn`](../DFVS/RamArrayStack.lean#L95-L98) | §19 |
| [`Indexed.ArrayStack.Matches.rec`](../DFVS/RamArrayStack.lean#L95-L98) | §19 |
| [`Indexed.ArrayStack.Matches.recOn`](../DFVS/RamArrayStack.lean#L95-L98) | §19 |
| [`Indexed.ArrayStack.Matches.run`](../DFVS/RamArrayStack.lean#L96-L97) | §19 |
| [`Indexed.ArrayStack.Matches.done`](../DFVS/RamArrayStack.lean#L98) | §19 |
| [`Indexed.ArrayStack.Matches.pointer`](../DFVS/RamArrayStack.lean#L100-L101) · [statement](../DFVS/RamArrayStack.lean#L100-L101) · [proof](../DFVS/RamArrayStack.lean#L101) | §19 |
| [`Indexed.ArrayStack.Matches.advance`](../DFVS/RamArrayStack.lean#L103-L124) · [statement](../DFVS/RamArrayStack.lean#L103-L105) · [proof](../DFVS/RamArrayStack.lean#L106-L124) | [arrays L67](arrays.tex#L67) |
| [`Indexed.ArrayStack.depth`](../DFVS/RamArrayStack.lean#L128-L131) | [arrays L28](arrays.tex#L28) |
| [`Indexed.ArrayStack.depth_lt_time`](../DFVS/RamArrayStack.lean#L133-L142) · [statement](../DFVS/RamArrayStack.lean#L133) · [proof](../DFVS/RamArrayStack.lean#L134-L142) | §19 |
| [`Indexed.ArrayStack.live_exact`](../DFVS/RamArrayStack.lean#L146-L188) · [statement](../DFVS/RamArrayStack.lean#L146-L148) · [proof](../DFVS/RamArrayStack.lean#L149-L188) | [arrays L42](arrays.tex#L42), [arrays L48](arrays.tex#L48) |
| [`Indexed.ArrayStack.live_bound`](../DFVS/RamArrayStack.lean#L190-L196) · [statement](../DFVS/RamArrayStack.lean#L190-L191) · [proof](../DFVS/RamArrayStack.lean#L192-L196) | §19 |
| [`Indexed.ArrayStack.simulate_depth`](../DFVS/RamArrayStack.lean#L198-L204) · [statement](../DFVS/RamArrayStack.lean#L198-L199) · [proof](../DFVS/RamArrayStack.lean#L200-L204) | §19 |
| [`Indexed.ArrayStack.simulate`](../DFVS/RamArrayStack.lean#L206-L208) · [statement](../DFVS/RamArrayStack.lean#L206-L207) · [proof](../DFVS/RamArrayStack.lean#L208) | §19 |
| [`Indexed.ArrayStack.peak`](../DFVS/RamArrayStack.lean#L210-L216) · [statement](../DFVS/RamArrayStack.lean#L210-L212) · [proof](../DFVS/RamArrayStack.lean#L213-L216) | [arrays L42](arrays.tex#L42), [arrays L48](arrays.tex#L48) |
| [`Indexed.ArrayStack.first_depth`](../DFVS/RamArrayStack.lean#L218-L235) · [statement](../DFVS/RamArrayStack.lean#L218-L221) · [proof](../DFVS/RamArrayStack.lean#L222-L235) | [arrays L42](arrays.tex#L42), [arrays L48](arrays.tex#L48) |
| [`Indexed.ArrayStack.first`](../DFVS/RamArrayStack.lean#L237-L241) · [statement](../DFVS/RamArrayStack.lean#L237-L240) · [proof](../DFVS/RamArrayStack.lean#L241) | §19 |
| [`Indexed.ArrayStack.dispatch`](../DFVS/RamArrayStack.lean#L245-L250) | §19 |
| [`Indexed.ArrayStack.dispatch_first`](../DFVS/RamArrayStack.lean#L252-L277) · [statement](../DFVS/RamArrayStack.lean#L252-L256) · [proof](../DFVS/RamArrayStack.lean#L257-L277) | [arrays L95](arrays.tex#L95) |
| [`Indexed.ArrayStack.dispatch_exact`](../DFVS/RamArrayStack.lean#L279-L282) · [statement](../DFVS/RamArrayStack.lean#L279-L280) · [proof](../DFVS/RamArrayStack.lean#L281-L282) | §19 |
| [`Indexed.ArrayStack.unwrap`](../DFVS/RamArrayStack.lean#L284-L288) (private) | §19 |
| [`Indexed.ArrayStack.unwrap_eq`](../DFVS/RamArrayStack.lean#L290-L291) (private) · [statement](../DFVS/RamArrayStack.lean#L290-L291) · [proof](../DFVS/RamArrayStack.lean#L291) | §19 |
| [`Indexed.ArrayStack.runWith`](../DFVS/RamArrayStack.lean#L295-L297) | §19 |
| [`Indexed.ArrayStack.runWith_eq`](../DFVS/RamArrayStack.lean#L299-L307) · [statement](../DFVS/RamArrayStack.lean#L299-L300) · [proof](../DFVS/RamArrayStack.lean#L301-L307) | [arrays L72](arrays.tex#L72), [arrays L78](arrays.tex#L78) |
| [`Indexed.ArrayStack.calls`](../DFVS/RamArrayStack.lean#L316-L319) | [arrays L28](arrays.tex#L28) |
| [`Indexed.ArrayStack.calls_bound`](../DFVS/RamArrayStack.lean#L321-L330) · [statement](../DFVS/RamArrayStack.lean#L321) · [proof](../DFVS/RamArrayStack.lean#L322-L330) | [arrays L72](arrays.tex#L72), [arrays L78](arrays.tex#L78) |
| [`Indexed.ArrayStack.bill`](../DFVS/RamArrayStack.lean#L332-L334) | §19 |
| [`Indexed.ArrayStack.bill_add`](../DFVS/RamArrayStack.lean#L336-L341) (private) · [statement](../DFVS/RamArrayStack.lean#L336-L337) · [proof](../DFVS/RamArrayStack.lean#L338-L341) | §19 |
| [`Indexed.ArrayStack.bill_congr`](../DFVS/RamArrayStack.lean#L343-L352) (private) · [statement](../DFVS/RamArrayStack.lean#L343-L346) · [proof](../DFVS/RamArrayStack.lean#L347-L352) | §19 |
| [`Indexed.ArrayStack.cellOps`](../DFVS/RamArrayStack.lean#L356-L359) | §19 |
| [`Indexed.ArrayStack.exitOps`](../DFVS/RamArrayStack.lean#L361-L363) (private) | §19 |
| [`Indexed.ArrayStack.abstractOps`](../DFVS/RamArrayStack.lean#L365-L369) (private) | §19 |
| [`Indexed.ArrayStack.ops_match`](../DFVS/RamArrayStack.lean#L371-L383) (private) · [statement](../DFVS/RamArrayStack.lean#L371-L373) · [proof](../DFVS/RamArrayStack.lean#L374-L383) | §19 |
| [`Indexed.ArrayStack.abstract_bill`](../DFVS/RamArrayStack.lean#L385-L397) (private) · [statement](../DFVS/RamArrayStack.lean#L385-L387) · [proof](../DFVS/RamArrayStack.lean#L388-L397) | §19 |
| [`Indexed.ArrayStack.cell_ops_exact`](../DFVS/RamArrayStack.lean#L399-L409) · [statement](../DFVS/RamArrayStack.lean#L399-L402) · [proof](../DFVS/RamArrayStack.lean#L403-L409) | [arrays L72](arrays.tex#L72), [arrays L78](arrays.tex#L78), [stack L93](stack.tex#L93) |

### [RamBuckets](../DFVS/RamBuckets.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Buckets.Arc`](../DFVS/RamBuckets.lean#L17) | §19 |
| [`Indexed.Buckets.Rows`](../DFVS/RamBuckets.lean#L18) | §19 |
| [`Indexed.Buckets.Marks`](../DFVS/RamBuckets.lean#L19) | §19 |
| [`Indexed.Buckets.State`](../DFVS/RamBuckets.lean#L20) | §19 |
| [`Indexed.Buckets.fill`](../DFVS/RamBuckets.lean#L23-L27) | §19 |
| [`Indexed.Buckets.fill_time`](../DFVS/RamBuckets.lean#L29-L34) · [statement](../DFVS/RamBuckets.lean#L29) · [proof](../DFVS/RamBuckets.lean#L30-L34) | [arrays L135](arrays.tex#L135) |
| [`Indexed.Buckets.fill_get`](../DFVS/RamBuckets.lean#L36-L46) (private) · [statement](../DFVS/RamBuckets.lean#L36-L37) · [proof](../DFVS/RamBuckets.lean#L38-L46) | §19 |
| [`Indexed.Buckets.get_set`](../DFVS/RamBuckets.lean#L48-L51) (private) · [statement](../DFVS/RamBuckets.lean#L48-L49) · [proof](../DFVS/RamBuckets.lean#L50-L51) | §19 |
| [`Indexed.Buckets.push`](../DFVS/RamBuckets.lean#L54-L55) | §19 |
| [`Indexed.Buckets.build`](../DFVS/RamBuckets.lean#L57-L59) | [arrays L101](arrays.tex#L101) |
| [`Indexed.Buckets.cells`](../DFVS/RamBuckets.lean#L61) | §19 |
| [`Indexed.Buckets.push_cells`](../DFVS/RamBuckets.lean#L63-L71) · [statement](../DFVS/RamBuckets.lean#L63) · [proof](../DFVS/RamBuckets.lean#L64-L71) | §19 |
| [`Indexed.Buckets.scan_cells`](../DFVS/RamBuckets.lean#L73-L79) · [statement](../DFVS/RamBuckets.lean#L73-L74) · [proof](../DFVS/RamBuckets.lean#L75-L79) | §19 |
| [`Indexed.Buckets.build_cells`](../DFVS/RamBuckets.lean#L81-L83) · [statement](../DFVS/RamBuckets.lean#L81) · [proof](../DFVS/RamBuckets.lean#L82-L83) | [arrays L139](arrays.tex#L139) |
| [`Indexed.Buckets.build_time`](../DFVS/RamBuckets.lean#L85-L88) · [statement](../DFVS/RamBuckets.lean#L85-L86) · [proof](../DFVS/RamBuckets.lean#L87-L88) | §19 |
| [`Indexed.Buckets.push_mem`](../DFVS/RamBuckets.lean#L90-L96) (private) · [statement](../DFVS/RamBuckets.lean#L90-L91) · [proof](../DFVS/RamBuckets.lean#L92-L96) | §19 |
| [`Indexed.Buckets.scan_mem`](../DFVS/RamBuckets.lean#L98-L104) (private) · [statement](../DFVS/RamBuckets.lean#L98-L99) · [proof](../DFVS/RamBuckets.lean#L100-L104) | §19 |
| [`Indexed.Buckets.build_mem`](../DFVS/RamBuckets.lean#L106-L109) · [statement](../DFVS/RamBuckets.lean#L106-L107) · [proof](../DFVS/RamBuckets.lean#L108-L109) | [arrays L121](arrays.tex#L121) |
| [`Indexed.Buckets.emit`](../DFVS/RamBuckets.lean#L113-L115) | §19 |
| [`Indexed.Buckets.visit`](../DFVS/RamBuckets.lean#L117-L121) | [arrays L101](arrays.tex#L101) |
| [`Indexed.Buckets.load`](../DFVS/RamBuckets.lean#L123-L128) | [relax L110](relax.tex#L110) |
| [`Indexed.Buckets.visit_time`](../DFVS/RamBuckets.lean#L130-L137) · [statement](../DFVS/RamBuckets.lean#L130-L131) · [proof](../DFVS/RamBuckets.lean#L132-L137) | §19 |
| [`Indexed.Buckets.visit_vertices_time`](../DFVS/RamBuckets.lean#L139-L145) · [statement](../DFVS/RamBuckets.lean#L139-L140) · [proof](../DFVS/RamBuckets.lean#L141-L145) | §19 |
| [`Indexed.Buckets.load_time_eq`](../DFVS/RamBuckets.lean#L147-L151) · [statement](../DFVS/RamBuckets.lean#L147-L148) · [proof](../DFVS/RamBuckets.lean#L149-L151) | [arrays L111](arrays.tex#L111), [arrays L117](arrays.tex#L117) |
| [`Indexed.Buckets.load_time`](../DFVS/RamBuckets.lean#L153-L156) · [statement](../DFVS/RamBuckets.lean#L153-L154) · [proof](../DFVS/RamBuckets.lean#L155-L156) | §19 |
| [`Indexed.Buckets.Stamped`](../DFVS/RamBuckets.lean#L160-L161) (private) | §19 |
| [`Indexed.Buckets.Fresh`](../DFVS/RamBuckets.lean#L164-L165) (private) | §19 |
| [`Indexed.Buckets.Fresh.stamped`](../DFVS/RamBuckets.lean#L167-L168) (private) · [statement](../DFVS/RamBuckets.lean#L167) · [proof](../DFVS/RamBuckets.lean#L168) | §19 |
| [`Indexed.Buckets.emit_spec`](../DFVS/RamBuckets.lean#L170-L200) (private) · [statement](../DFVS/RamBuckets.lean#L170-L175) · [proof](../DFVS/RamBuckets.lean#L176-L200) | §19 |
| [`Indexed.Buckets.row_spec`](../DFVS/RamBuckets.lean#L202-L219) (private) · [statement](../DFVS/RamBuckets.lean#L202-L207) · [proof](../DFVS/RamBuckets.lean#L208-L219) | §19 |
| [`Indexed.Buckets.visit_spec`](../DFVS/RamBuckets.lean#L221-L245) (private) · [statement](../DFVS/RamBuckets.lean#L221-L227) · [proof](../DFVS/RamBuckets.lean#L228-L245) | §19 |
| [`Indexed.Buckets.all_rows`](../DFVS/RamBuckets.lean#L247-L264) (private) · [statement](../DFVS/RamBuckets.lean#L247-L250) · [proof](../DFVS/RamBuckets.lean#L251-L264) | §19 |
| [`Indexed.Buckets.load_spec`](../DFVS/RamBuckets.lean#L266-L276) · [statement](../DFVS/RamBuckets.lean#L266-L269) · [proof](../DFVS/RamBuckets.lean#L270-L276) | [arrays L111](arrays.tex#L111), [arrays L117](arrays.tex#L117) |
| [`Indexed.Buckets.load_valid`](../DFVS/RamBuckets.lean#L278-L279) · [statement](../DFVS/RamBuckets.lean#L278) · [proof](../DFVS/RamBuckets.lean#L279) | §19 |
| [`Indexed.Buckets.load_rel`](../DFVS/RamBuckets.lean#L281-L283) · [statement](../DFVS/RamBuckets.lean#L281-L282) · [proof](../DFVS/RamBuckets.lean#L283) | §19 |
| [`Indexed.Buckets.load_vol`](../DFVS/RamBuckets.lean#L285-L289) · [statement](../DFVS/RamBuckets.lean#L285-L286) · [proof](../DFVS/RamBuckets.lean#L287-L289) | §19 |
| [`Indexed.Buckets.build_prefix`](../DFVS/RamBuckets.lean#L295-L297) · [statement](../DFVS/RamBuckets.lean#L295-L296) · [proof](../DFVS/RamBuckets.lean#L297) | §19 |
| [`Indexed.Buckets.push_extends`](../DFVS/RamBuckets.lean#L299-L309) (private) · [statement](../DFVS/RamBuckets.lean#L299-L300) · [proof](../DFVS/RamBuckets.lean#L301-L309) | §19 |
| [`Indexed.Buckets.build_suffix`](../DFVS/RamBuckets.lean#L311-L314) · [statement](../DFVS/RamBuckets.lean#L311-L312) · [proof](../DFVS/RamBuckets.lean#L313-L314) | [arrays L158](arrays.tex#L158) |
| [`Indexed.Buckets.row_extends`](../DFVS/RamBuckets.lean#L316-L326) (private) · [statement](../DFVS/RamBuckets.lean#L316-L317) · [proof](../DFVS/RamBuckets.lean#L318-L326) | §19 |
| [`Indexed.Buckets.visit_extends`](../DFVS/RamBuckets.lean#L328-L334) (private) · [statement](../DFVS/RamBuckets.lean#L328-L329) · [proof](../DFVS/RamBuckets.lean#L330-L334) | §19 |
| [`Indexed.Buckets.visit_append`](../DFVS/RamBuckets.lean#L336-L342) (private) · [statement](../DFVS/RamBuckets.lean#L336-L337) · [proof](../DFVS/RamBuckets.lean#L338-L342) | §19 |
| [`Indexed.Buckets.output_prefix`](../DFVS/RamBuckets.lean#L346-L354) · [statement](../DFVS/RamBuckets.lean#L346-L351) · [proof](../DFVS/RamBuckets.lean#L352-L354) | [arrays L159](arrays.tex#L159) |
| [`Indexed.Buckets.storage`](../DFVS/RamBuckets.lean#L359-L362) | §19 |
| [`Indexed.Buckets.load_storage`](../DFVS/RamBuckets.lean#L364-L368) · [statement](../DFVS/RamBuckets.lean#L364-L365) · [proof](../DFVS/RamBuckets.lean#L366-L368) | [arrays L145](arrays.tex#L145), [arrays L151](arrays.tex#L151) |
| [`Indexed.Buckets.depth`](../DFVS/RamBuckets.lean#L371-L373) | §19 |
| [`Indexed.Buckets.frames`](../DFVS/RamBuckets.lean#L375-L377) | §19 |
| [`Indexed.Buckets.step_frames`](../DFVS/RamBuckets.lean#L379-L390) (private) · [statement](../DFVS/RamBuckets.lean#L379-L380) · [proof](../DFVS/RamBuckets.lean#L381-L390) | §19 |
| [`Indexed.Buckets.steps_frames`](../DFVS/RamBuckets.lean#L392-L410) (private) · [statement](../DFVS/RamBuckets.lean#L392-L393) · [proof](../DFVS/RamBuckets.lean#L394-L410) | §19 |
| [`Indexed.Buckets.load_space`](../DFVS/RamBuckets.lean#L413-L419) · [statement](../DFVS/RamBuckets.lean#L413-L415) · [proof](../DFVS/RamBuckets.lean#L416-L419) | [arrays L145](arrays.tex#L145), [arrays L151](arrays.tex#L151) |

### [RamCertificate](../DFVS/RamCertificate.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Certificate.Good`](../DFVS/RamCertificate.lean#L17-L18) | [arrays L168](arrays.tex#L168) |
| [`Indexed.Certificate.mask`](../DFVS/RamCertificate.lean#L20) | [arrays L168](arrays.tex#L168) |
| [`Indexed.Certificate.mem_mask`](../DFVS/RamCertificate.lean#L22-L23) · [statement](../DFVS/RamCertificate.lean#L22-L23) · [proof](../DFVS/RamCertificate.lean#L23) | §19 |
| [`Indexed.Certificate.Good.transfer`](../DFVS/RamCertificate.lean#L29-L31) · [statement](../DFVS/RamCertificate.lean#L29-L30) · [proof](../DFVS/RamCertificate.lean#L31) | [arrays L250](arrays.tex#L250) |
| [`Indexed.Certificate.Good.decrease`](../DFVS/RamCertificate.lean#L33-L41) · [statement](../DFVS/RamCertificate.lean#L33-L34) · [proof](../DFVS/RamCertificate.lean#L35-L41) | §19 |
| [`Indexed.Certificate.sound`](../DFVS/RamCertificate.lean#L43-L45) · [statement](../DFVS/RamCertificate.lean#L43-L44) · [proof](../DFVS/RamCertificate.lean#L45) | [arrays L180](arrays.tex#L180) |
| [`Indexed.Certificate.entries`](../DFVS/RamCertificate.lean#L48-L52) | §19 |
| [`Indexed.Certificate.entries_get`](../DFVS/RamCertificate.lean#L54-L64) (private) · [statement](../DFVS/RamCertificate.lean#L54-L55) · [proof](../DFVS/RamCertificate.lean#L56-L64) | §19 |
| [`Indexed.Certificate.time_entries`](../DFVS/RamCertificate.lean#L66-L72) · [statement](../DFVS/RamCertificate.lean#L66-L67) · [proof](../DFVS/RamCertificate.lean#L68-L72) | [arrays L213](arrays.tex#L213) |
| [`Indexed.Certificate.build`](../DFVS/RamCertificate.lean#L74-L76) | §19 |
| [`Indexed.Certificate.build_get`](../DFVS/RamCertificate.lean#L78-L82) · [statement](../DFVS/RamCertificate.lean#L78-L80) · [proof](../DFVS/RamCertificate.lean#L81-L82) | §19 |
| [`Indexed.Certificate.mask_build`](../DFVS/RamCertificate.lean#L84-L87) · [statement](../DFVS/RamCertificate.lean#L84-L85) · [proof](../DFVS/RamCertificate.lean#L86-L87) | [relax L114](relax.tex#L114) |
| [`Indexed.Certificate.time_build`](../DFVS/RamCertificate.lean#L91-L97) · [statement](../DFVS/RamCertificate.lean#L91-L92) · [proof](../DFVS/RamCertificate.lean#L93-L97) | [arrays L184](arrays.tex#L184), [arrays L191](arrays.tex#L191) |
| [`Indexed.Certificate.small`](../DFVS/RamCertificate.lean#L99-L105) · [statement](../DFVS/RamCertificate.lean#L99-L100) · [proof](../DFVS/RamCertificate.lean#L101-L105) | [arrays L184](arrays.tex#L184), [arrays L191](arrays.tex#L191), [relax L114](relax.tex#L114) |
| [`Indexed.Certificate.good`](../DFVS/RamCertificate.lean#L107-L125) · [statement](../DFVS/RamCertificate.lean#L107-L108) · [proof](../DFVS/RamCertificate.lean#L109-L125) | [relax L109](relax.tex#L109) |
| [`Indexed.Certificate.good_iff`](../DFVS/RamCertificate.lean#L127-L132) · [statement](../DFVS/RamCertificate.lean#L127-L128) · [proof](../DFVS/RamCertificate.lean#L129-L132) | [arrays L184](arrays.tex#L184), [arrays L191](arrays.tex#L191) |

### [RamPacked](../DFVS/RamPacked.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Packed.finish`](../DFVS/RamPacked.lean#L21-L25) | §19 |
| [`Indexed.Packed.finish_spec`](../DFVS/RamPacked.lean#L27-L47) · [statement](../DFVS/RamPacked.lean#L27-L32) · [proof](../DFVS/RamPacked.lean#L33-L47) | [arrays L254](arrays.tex#L254) |
| [`Indexed.Packed.program`](../DFVS/RamPacked.lean#L53-L56) | [arrays L219](arrays.tex#L219) |
| [`Indexed.Packed.budget`](../DFVS/RamPacked.lean#L58-L74) (private) · [statement](../DFVS/RamPacked.lean#L58-L61) · [proof](../DFVS/RamPacked.lean#L62-L74) | §19 |
| [`Indexed.Packed.program_spec`](../DFVS/RamPacked.lean#L78-L109) · [statement](../DFVS/RamPacked.lean#L78-L83) · [proof](../DFVS/RamPacked.lean#L84-L109) | [arrays L227](arrays.tex#L227), [arrays L241](arrays.tex#L241) |
| [`Indexed.Packed.fits`](../DFVS/RamPacked.lean#L111-L112) · [statement](../DFVS/RamPacked.lean#L111) · [proof](../DFVS/RamPacked.lean#L112) | §19 |
| [`Indexed.Packed.solve`](../DFVS/RamPacked.lean#L115-L117) | [arrays L219](arrays.tex#L219) |
| [`Indexed.Packed.solve_eq`](../DFVS/RamPacked.lean#L119-L120) · [statement](../DFVS/RamPacked.lean#L119) · [proof](../DFVS/RamPacked.lean#L120) | §19 |
| [`Indexed.Packed.solve_spec`](../DFVS/RamPacked.lean#L122-L129) · [statement](../DFVS/RamPacked.lean#L122-L127) · [proof](../DFVS/RamPacked.lean#L128-L129) | [arrays L227](arrays.tex#L227), [arrays L241](arrays.tex#L241) |
| [`Indexed.Packed.first_halt`](../DFVS/RamPacked.lean#L133-L150) · [statement](../DFVS/RamPacked.lean#L133-L144) · [proof](../DFVS/RamPacked.lean#L145-L150) | [arrays L227](arrays.tex#L227), [arrays L241](arrays.tex#L241) |
| [`Indexed.Packed.certificate_fits`](../DFVS/RamPacked.lean#L154-L161) · [statement](../DFVS/RamPacked.lean#L154-L155) · [proof](../DFVS/RamPacked.lean#L156-L161) | [arrays L259](arrays.tex#L259) |
| [`Indexed.Packed.stack_cost`](../DFVS/RamPacked.lean#L165-L175) · [statement](../DFVS/RamPacked.lean#L165-L172) · [proof](../DFVS/RamPacked.lean#L173-L175) | [arrays L267](arrays.tex#L267) |
| [`Indexed.Packed.linear`](../DFVS/RamPacked.lean#L177-L183) · [statement](../DFVS/RamPacked.lean#L177-L178) · [proof](../DFVS/RamPacked.lean#L179-L183) | [arrays L263](arrays.tex#L263) |
| [`Indexed.Packed.capped`](../DFVS/RamPacked.lean#L187) | [limbs L145](limbs.tex#L145), [search L205](search.tex#L205) |
| [`Indexed.Packed.capped_spec`](../DFVS/RamPacked.lean#L189-L205) · [statement](../DFVS/RamPacked.lean#L189-L195) · [proof](../DFVS/RamPacked.lean#L196-L205) | [limbs L152](limbs.tex#L152), [limbs L164](limbs.tex#L164) |
| [`Indexed.Packed.capped_clock`](../DFVS/RamPacked.lean#L210-L226) · [statement](../DFVS/RamPacked.lean#L210-L218) · [proof](../DFVS/RamPacked.lean#L219-L226) | [limbs L152](limbs.tex#L152), [limbs L164](limbs.tex#L164) |

## [20. Addition in short words](limbs.tex)

### [RamLimb](../DFVS/RamLimb.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Limb.Digits`](../DFVS/RamLimb.lean#L22) | §20 |
| [`Indexed.Limb.wide`](../DFVS/RamLimb.lean#L25-L26) | §20 |
| [`Indexed.Limb.low`](../DFVS/RamLimb.lean#L28) | §20 |
| [`Indexed.Limb.high`](../DFVS/RamLimb.lean#L29) | §20 |
| [`Indexed.Limb.wide_exact`](../DFVS/RamLimb.lean#L31-L46) · [statement](../DFVS/RamLimb.lean#L31-L32) · [proof](../DFVS/RamLimb.lean#L33-L46) | [limbs L73](limbs.tex#L73) |
| [`Indexed.Limb.split`](../DFVS/RamLimb.lean#L48-L55) · [statement](../DFVS/RamLimb.lean#L48-L49) · [proof](../DFVS/RamLimb.lean#L50-L55) | [limbs L73](limbs.tex#L73) |
| [`Indexed.Limb.State.mk`](../DFVS/RamLimb.lean#L57) | §20 |
| [`Indexed.Limb.State.mk.noConfusion`](../DFVS/RamLimb.lean#L57) | §20 |
| [`Indexed.Limb.State`](../DFVS/RamLimb.lean#L57-L60) | [limbs L48](limbs.tex#L48) |
| [`Indexed.Limb.State.casesOn`](../DFVS/RamLimb.lean#L57-L60) | §20 |
| [`Indexed.Limb.State.noConfusion`](../DFVS/RamLimb.lean#L57-L60) | §20 |
| [`Indexed.Limb.State.rec`](../DFVS/RamLimb.lean#L57-L60) | §20 |
| [`Indexed.Limb.State.recOn`](../DFVS/RamLimb.lean#L57-L60) | §20 |
| [`Indexed.Limb.State.cursor`](../DFVS/RamLimb.lean#L58) | §20 |
| [`Indexed.Limb.State.out`](../DFVS/RamLimb.lean#L59) | §20 |
| [`Indexed.Limb.State.carry`](../DFVS/RamLimb.lean#L60) | §20 |
| [`Indexed.Limb.start`](../DFVS/RamLimb.lean#L62) | §20 |
| [`Indexed.Limb.done`](../DFVS/RamLimb.lean#L63) | §20 |
| [`Indexed.Limb.step`](../DFVS/RamLimb.lean#L67-L71) | [limbs L48](limbs.tex#L48) |
| [`Indexed.Limb.run`](../DFVS/RamLimb.lean#L73) | §20 |
| [`Indexed.Limb.step_done`](../DFVS/RamLimb.lean#L75-L76) · [statement](../DFVS/RamLimb.lean#L75) · [proof](../DFVS/RamLimb.lean#L76) | §20 |
| [`Indexed.Limb.partialValue`](../DFVS/RamLimb.lean#L79-L80) | §20 |
| [`Indexed.Limb.value`](../DFVS/RamLimb.lean#L82) | §20 |
| [`Indexed.Limb.partialValue_zero`](../DFVS/RamLimb.lean#L84) · [statement](../DFVS/RamLimb.lean#L84) · [proof](../DFVS/RamLimb.lean#L84) | §20 |
| [`Indexed.Limb.partialValue_succ`](../DFVS/RamLimb.lean#L86-L89) · [statement](../DFVS/RamLimb.lean#L86-L87) · [proof](../DFVS/RamLimb.lean#L88-L89) | §20 |
| [`Indexed.Limb.partialValue_set`](../DFVS/RamLimb.lean#L91-L97) · [statement](../DFVS/RamLimb.lean#L91-L92) · [proof](../DFVS/RamLimb.lean#L93-L97) | [limbs L81](limbs.tex#L81) |
| [`Indexed.Limb.partialValue_lt`](../DFVS/RamLimb.lean#L99-L107) · [statement](../DFVS/RamLimb.lean#L99) · [proof](../DFVS/RamLimb.lean#L100-L107) | [limbs L24](limbs.tex#L24) |
| [`Indexed.Limb.advance`](../DFVS/RamLimb.lean#L109-L122) (private) · [statement](../DFVS/RamLimb.lean#L109-L114) · [proof](../DFVS/RamLimb.lean#L115-L122) | §20 |
| [`Indexed.Limb.invariant`](../DFVS/RamLimb.lean#L124-L131) · [statement](../DFVS/RamLimb.lean#L124-L126) · [proof](../DFVS/RamLimb.lean#L127-L131) | [limbs L75](limbs.tex#L75) |
| [`Indexed.Limb.first`](../DFVS/RamLimb.lean#L134-L140) · [statement](../DFVS/RamLimb.lean#L134-L135) · [proof](../DFVS/RamLimb.lean#L136-L140) | [limbs L57](limbs.tex#L57), [limbs L68](limbs.tex#L68) |
| [`Indexed.Limb.run_spec`](../DFVS/RamLimb.lean#L142-L145) · [statement](../DFVS/RamLimb.lean#L142-L144) · [proof](../DFVS/RamLimb.lean#L145) | [limbs L57](limbs.tex#L57), [limbs L68](limbs.tex#L68) |
| [`Indexed.Limb.run_mod`](../DFVS/RamLimb.lean#L147-L150) · [statement](../DFVS/RamLimb.lean#L147-L148) · [proof](../DFVS/RamLimb.lean#L149-L150) | §20 |
| [`Indexed.Limb.run_exact`](../DFVS/RamLimb.lean#L152-L160) · [statement](../DFVS/RamLimb.lean#L152-L153) · [proof](../DFVS/RamLimb.lean#L154-L160) | [limbs L87](limbs.tex#L87) |
| [`Indexed.Limb.encode`](../DFVS/RamLimb.lean#L164-L165) | §20 |
| [`Indexed.Limb.partialValue_encode`](../DFVS/RamLimb.lean#L167-L174) · [statement](../DFVS/RamLimb.lean#L167-L168) · [proof](../DFVS/RamLimb.lean#L169-L174) | [limbs L40](limbs.tex#L40) |
| [`Indexed.Limb.value_encode`](../DFVS/RamLimb.lean#L176-L179) · [statement](../DFVS/RamLimb.lean#L176) · [proof](../DFVS/RamLimb.lean#L177-L179) | §20 |
| [`Indexed.Limb.count`](../DFVS/RamLimb.lean#L183) | [limbs L13](limbs.tex#L13) |
| [`Indexed.Limb.width`](../DFVS/RamLimb.lean#L184) | [limbs L13](limbs.tex#L13) |
| [`Indexed.Limb.Scalar`](../DFVS/RamLimb.lean#L185) | [limbs L13](limbs.tex#L13) |
| [`Indexed.Limb.scalar_capacity`](../DFVS/RamLimb.lean#L189-L195) · [statement](../DFVS/RamLimb.lean#L189) · [proof](../DFVS/RamLimb.lean#L190-L195) | [limbs L27](limbs.tex#L27), [limbs L33](limbs.tex#L33) |
| [`Indexed.Limb.capacity`](../DFVS/RamLimb.lean#L197-L199) · [statement](../DFVS/RamLimb.lean#L197) · [proof](../DFVS/RamLimb.lean#L198-L199) | §20 |
| [`Indexed.Limb.cursor_bound`](../DFVS/RamLimb.lean#L203-L207) · [statement](../DFVS/RamLimb.lean#L203) · [proof](../DFVS/RamLimb.lean#L204-L207) | [limbs L27](limbs.tex#L27), [limbs L33](limbs.tex#L33) |
| [`Indexed.Limb.short_word_overhead`](../DFVS/RamLimb.lean#L209-L220) · [statement](../DFVS/RamLimb.lean#L209-L210) · [proof](../DFVS/RamLimb.lean#L211-L220) | [limbs L93](limbs.tex#L93), [limbs L101](limbs.tex#L101) |
| [`Indexed.Limb.polynomial_overhead`](../DFVS/RamLimb.lean#L225-L232) · [statement](../DFVS/RamLimb.lean#L225-L226) · [proof](../DFVS/RamLimb.lean#L227-L232) | [limbs L93](limbs.tex#L93), [limbs L101](limbs.tex#L101) |
| [`Indexed.Limb.ofWord`](../DFVS/RamLimb.lean#L234) | §20 |
| [`Indexed.Limb.value_ofWord`](../DFVS/RamLimb.lean#L236-L237) · [statement](../DFVS/RamLimb.lean#L236) · [proof](../DFVS/RamLimb.lean#L237) | [limbs L42](limbs.tex#L42) |
| [`Indexed.Limb.sum_words`](../DFVS/RamLimb.lean#L239-L244) · [statement](../DFVS/RamLimb.lean#L239-L242) · [proof](../DFVS/RamLimb.lean#L243-L244) | [limbs L57](limbs.tex#L57), [limbs L68](limbs.tex#L68) |
| [`Indexed.Limb.step_serial`](../DFVS/RamLimb.lean#L249-L261) · [statement](../DFVS/RamLimb.lean#L249-L253) · [proof](../DFVS/RamLimb.lean#L254-L261) | §20 |
| [`Indexed.Limb.serialStep`](../DFVS/RamLimb.lean#L271-L274) | [limbs L107](limbs.tex#L107) |
| [`Indexed.Limb.serial_partial`](../DFVS/RamLimb.lean#L276-L285) (private) · [statement](../DFVS/RamLimb.lean#L276-L277) · [proof](../DFVS/RamLimb.lean#L278-L285) | §20 |
| [`Indexed.Limb.serial_pass`](../DFVS/RamLimb.lean#L287-L297) · [statement](../DFVS/RamLimb.lean#L287-L288) · [proof](../DFVS/RamLimb.lean#L289-L297) | [limbs L134](limbs.tex#L134) |
| [`Indexed.Limb.serial_value`](../DFVS/RamLimb.lean#L299-L319) · [statement](../DFVS/RamLimb.lean#L299-L302) · [proof](../DFVS/RamLimb.lean#L303-L319) | [limbs L136](limbs.tex#L136) |
| [`Indexed.Limb.serial_run`](../DFVS/RamLimb.lean#L325-L336) · [statement](../DFVS/RamLimb.lean#L325-L331) · [proof](../DFVS/RamLimb.lean#L332-L336) | [limbs L118](limbs.tex#L118), [limbs L128](limbs.tex#L128) |
| [`Indexed.Limb.Init.mk`](../DFVS/RamLimb.lean#L345) | §20 |
| [`Indexed.Limb.Init.mk.noConfusion`](../DFVS/RamLimb.lean#L345) | §20 |
| [`Indexed.Limb.Init`](../DFVS/RamLimb.lean#L345-L348) | §20 |
| [`Indexed.Limb.Init.casesOn`](../DFVS/RamLimb.lean#L345-L348) | §20 |
| [`Indexed.Limb.Init.noConfusion`](../DFVS/RamLimb.lean#L345-L348) | §20 |
| [`Indexed.Limb.Init.rec`](../DFVS/RamLimb.lean#L345-L348) | §20 |
| [`Indexed.Limb.Init.recOn`](../DFVS/RamLimb.lean#L345-L348) | §20 |
| [`Indexed.Limb.Init.cursor`](../DFVS/RamLimb.lean#L346) | §20 |
| [`Indexed.Limb.Init.zeros`](../DFVS/RamLimb.lean#L347) | §20 |
| [`Indexed.Limb.Init.ones`](../DFVS/RamLimb.lean#L348) | §20 |
| [`Indexed.Limb.initStep`](../DFVS/RamLimb.lean#L350-L355) | [limbs L107](limbs.tex#L107) |
| [`Indexed.Limb.seed`](../DFVS/RamLimb.lean#L357) | §20 |
| [`Indexed.Limb.seed_invariant`](../DFVS/RamLimb.lean#L359-L378) (private) · [statement](../DFVS/RamLimb.lean#L359-L362) · [proof](../DFVS/RamLimb.lean#L363-L378) | §20 |
| [`Indexed.Limb.seed_spec`](../DFVS/RamLimb.lean#L380-L386) · [statement](../DFVS/RamLimb.lean#L380-L383) · [proof](../DFVS/RamLimb.lean#L384-L386) | [limbs L131](limbs.tex#L131) |
| [`Indexed.Limb.serial_from_scratch`](../DFVS/RamLimb.lean#L390-L410) · [statement](../DFVS/RamLimb.lean#L390-L395) · [proof](../DFVS/RamLimb.lean#L396-L410) | [limbs L118](limbs.tex#L118), [limbs L128](limbs.tex#L128) |

## [21. Checking a certificate on a word RAM](flat.tex)

### [Frontier](../frontier/Frontier.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.program`](../frontier/Frontier.lean#L20-L31) | [flat L56](flat.tex#L56) |
| [`Flat.program_length`](../frontier/Frontier.lean#L33) · [statement](../frontier/Frontier.lean#L33) · [proof](../frontier/Frontier.lean#L33) | [flat L91](flat.tex#L91) |
| [`Flat.deterministic`](../frontier/Frontier.lean#L35-L37) · [statement](../frontier/Frontier.lean#L35) · [proof](../frontier/Frontier.lean#L36-L37) | [flat L91](flat.tex#L91) |
| [`Flat.endpoints`](../frontier/Frontier.lean#L41-L43) | [flat L14](flat.tex#L14) |
| [`Flat.encode`](../frontier/Frontier.lean#L45-L46) | [flat L14](flat.tex#L14) |
| [`Flat.width`](../frontier/Frontier.lean#L48) | §21 |
| [`Flat.cost`](../frontier/Frontier.lean#L50) | §21 |
| [`Flat.length_endpoints`](../frontier/Frontier.lean#L52-L56) · [statement](../frontier/Frontier.lean#L52-L53) · [proof](../frontier/Frontier.lean#L54-L56) | [flat L38](flat.tex#L38) |
| [`Flat.length_encode`](../frontier/Frontier.lean#L58-L60) · [statement](../frontier/Frontier.lean#L58-L59) · [proof](../frontier/Frontier.lean#L60) | [flat L28](flat.tex#L28), [flat L37](flat.tex#L37) |
| [`Flat.fits`](../frontier/Frontier.lean#L62-L87) · [statement](../frontier/Frontier.lean#L62-L63) · [proof](../frontier/Frontier.lean#L64-L87) | [flat L28](flat.tex#L28), [flat L37](flat.tex#L37) |
| [`Flat.Segment`](../frontier/Frontier.lean#L90-L91) | [flat L46](flat.tex#L46) |
| [`Flat.Segment.cons`](../frontier/Frontier.lean#L95-L97) · [statement](../frontier/Frontier.lean#L95-L96) · [proof](../frontier/Frontier.lean#L97) | [flat L52](flat.tex#L52) |
| [`Flat.Segment.append`](../frontier/Frontier.lean#L99-L103) · [statement](../frontier/Frontier.lean#L99-L100) · [proof](../frontier/Frontier.lean#L101-L103) | [flat L52](flat.tex#L52) |
| [`Flat.Segment.init`](../frontier/Frontier.lean#L105-L109) · [statement](../frontier/Frontier.lean#L105) · [proof](../frontier/Frontier.lean#L106-L109) | §21 |
| [`Flat.Checks`](../frontier/Frontier.lean#L112-L113) | [flat L93](flat.tex#L93) |
| [`Flat.Checks.weaken`](../frontier/Frontier.lean#L117-L120) · [statement](../frontier/Frontier.lean#L117-L118) · [proof](../frontier/Frontier.lean#L119-L120) | §21 |
| [`Flat.Checks.head`](../frontier/Frontier.lean#L122-L125) · [statement](../frontier/Frontier.lean#L122-L123) · [proof](../frontier/Frontier.lean#L124-L125) | [flat L96](flat.tex#L96) |
| [`Flat.op`](../frontier/Frontier.lean#L127-L129) · [statement](../frontier/Frontier.lean#L127-L128) · [proof](../frontier/Frontier.lean#L129) | §21 |
| [`Flat.yes`](../frontier/Frontier.lean#L131-L135) · [statement](../frontier/Frontier.lean#L131-L132) · [proof](../frontier/Frontier.lean#L133-L135) | §21 |
| [`Flat.no`](../frontier/Frontier.lean#L137-L141) · [statement](../frontier/Frontier.lean#L137-L138) · [proof](../frontier/Frontier.lean#L139-L141) | §21 |
| [`Flat.regs`](../frontier/Frontier.lean#L143-L144) | [flat L46](flat.tex#L46) |
| [`Flat.set1`](../frontier/Frontier.lean#L146-L153) · [statement](../frontier/Frontier.lean#L146-L147) · [proof](../frontier/Frontier.lean#L148-L153) | §21 |
| [`Flat.set2`](../frontier/Frontier.lean#L155-L162) · [statement](../frontier/Frontier.lean#L155-L156) · [proof](../frontier/Frontier.lean#L157-L162) | §21 |
| [`Flat.set3`](../frontier/Frontier.lean#L164-L171) · [statement](../frontier/Frontier.lean#L164-L165) · [proof](../frontier/Frontier.lean#L166-L171) | §21 |
| [`Flat.set4`](../frontier/Frontier.lean#L173-L180) · [statement](../frontier/Frontier.lean#L173-L174) · [proof](../frontier/Frontier.lean#L175-L180) | §21 |
| [`Flat.set5`](../frontier/Frontier.lean#L182-L189) · [statement](../frontier/Frontier.lean#L182-L183) · [proof](../frontier/Frontier.lean#L184-L189) | §21 |
| [`Flat.set6`](../frontier/Frontier.lean#L191-L198) · [statement](../frontier/Frontier.lean#L191-L192) · [proof](../frontier/Frontier.lean#L193-L198) | §21 |
| [`Flat.set7`](../frontier/Frontier.lean#L200-L207) · [statement](../frontier/Frontier.lean#L200-L201) · [proof](../frontier/Frontier.lean#L202-L207) | §21 |
| [`Flat.inc`](../frontier/Frontier.lean#L209-L214) · [statement](../frontier/Frontier.lean#L209-L211) · [proof](../frontier/Frontier.lean#L212-L214) | §21 |
| [`Flat.load4`](../frontier/Frontier.lean#L216-L223) · [statement](../frontier/Frontier.lean#L216-L219) · [proof](../frontier/Frontier.lean#L220-L223) | §21 |
| [`Flat.load5`](../frontier/Frontier.lean#L225-L232) · [statement](../frontier/Frontier.lean#L225-L228) · [proof](../frontier/Frontier.lean#L229-L232) | §21 |
| [`Flat.reject`](../frontier/Frontier.lean#L234-L235) · [statement](../frontier/Frontier.lean#L234) · [proof](../frontier/Frontier.lean#L235) | §21 |
| [`Flat.accept`](../frontier/Frontier.lean#L237-L238) · [statement](../frontier/Frontier.lean#L237) · [proof](../frontier/Frontier.lean#L238) | §21 |
| [`Flat.good_cons`](../frontier/Frontier.lean#L240-L248) · [statement](../frontier/Frontier.lean#L240-L241) · [proof](../frontier/Frontier.lean#L242-L248) | §21 |
| [`Flat.edges`](../frontier/Frontier.lean#L250-L287) · [statement](../frontier/Frontier.lean#L250-L253) · [proof](../frontier/Frontier.lean#L254-L287) | [flat L98](flat.tex#L98) |
| [`Flat.ranks`](../frontier/Frontier.lean#L289-L327) · [statement](../frontier/Frontier.lean#L289-L294) · [proof](../frontier/Frontier.lean#L295-L327) | [flat L106](flat.tex#L106) |
| [`Flat.count`](../frontier/Frontier.lean#L329-L339) · [statement](../frontier/Frontier.lean#L329-L330) · [proof](../frontier/Frontier.lean#L331-L339) | [flat L113](flat.tex#L113) |
| [`Flat.header`](../frontier/Frontier.lean#L341-L353) · [statement](../frontier/Frontier.lean#L341-L343) · [proof](../frontier/Frontier.lean#L344-L353) | [flat L114](flat.tex#L114) |
| [`Flat.init_regs`](../frontier/Frontier.lean#L355-L362) · [statement](../frontier/Frontier.lean#L355-L356) · [proof](../frontier/Frontier.lean#L357-L362) | §21 |
| [`Flat.verify`](../frontier/Frontier.lean#L366-L392) · [statement](../frontier/Frontier.lean#L366-L369) · [proof](../frontier/Frontier.lean#L370-L392) | [flat L82](flat.tex#L82), [flat L89](flat.tex#L89) |
| [`Flat.check`](../frontier/Frontier.lean#L395-L396) | [flat L56](flat.tex#L56) |
| [`Flat.run_spec`](../frontier/Frontier.lean#L398-L403) · [statement](../frontier/Frontier.lean#L398-L401) · [proof](../frontier/Frontier.lean#L402-L403) | [flat L82](flat.tex#L82), [flat L89](flat.tex#L89) |
| [`Flat.bounded`](../frontier/Frontier.lean#L405-L409) · [statement](../frontier/Frontier.lean#L405-L408) · [proof](../frontier/Frontier.lean#L409) | [flat L28](flat.tex#L28), [flat L37](flat.tex#L37) |
| [`Flat.Accepted`](../frontier/Frontier.lean#L413-L414) | [flat L132](flat.tex#L132) |
| [`Flat.accepted_iff`](../frontier/Frontier.lean#L416-L427) · [statement](../frontier/Frontier.lean#L416-L418) · [proof](../frontier/Frontier.lean#L419-L427) | [flat L134](flat.tex#L134) |
| [`Flat.feasible_iff`](../frontier/Frontier.lean#L431-L450) · [statement](../frontier/Frontier.lean#L431-L433) · [proof](../frontier/Frontier.lean#L434-L450) | [flat L121](flat.tex#L121), [flat L130](flat.tex#L130) |
| [`Flat.solver`](../frontier/Frontier.lean#L453-L474) · [statement](../frontier/Frontier.lean#L453-L457) · [proof](../frontier/Frontier.lean#L458-L474) | [flat L121](flat.tex#L121), [flat L130](flat.tex#L130) |
| [`Flat.capped_solver`](../frontier/Frontier.lean#L477-L487) · [statement](../frontier/Frontier.lean#L477-L481) · [proof](../frontier/Frontier.lean#L482-L487) | [flat L121](flat.tex#L121), [flat L130](flat.tex#L130) |

### [Stack](../frontier/Stack.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Stack.Block`](../frontier/Stack.lean#L17) | §21 |
| [`Flat.Stack.setup`](../frontier/Stack.lean#L19) | §21 |
| [`Flat.Stack.push`](../frontier/Stack.lean#L20) | [stack L9](stack.tex#L9) |
| [`Flat.Stack.pop`](../frontier/Stack.lean#L21) | [stack L9](stack.tex#L9) |
| [`Flat.Stack.ready`](../frontier/Stack.lean#L23) | §21 |
| [`Flat.Stack.pushed`](../frontier/Stack.lean#L24) | §21 |
| [`Flat.Stack.popped`](../frontier/Stack.lean#L25) | §21 |
| [`Flat.Stack.pair_runs`](../frontier/Stack.lean#L30-L46) (private) · [statement](../frontier/Stack.lean#L30-L32) · [proof](../frontier/Stack.lean#L33-L46) | §21 |
| [`Flat.Stack.setup_runs`](../frontier/Stack.lean#L48-L50) · [statement](../frontier/Stack.lean#L48-L49) · [proof](../frontier/Stack.lean#L50) | [stack L51](stack.tex#L51) |
| [`Flat.Stack.push_runs`](../frontier/Stack.lean#L52-L56) · [statement](../frontier/Stack.lean#L52-L53) · [proof](../frontier/Stack.lean#L54-L56) | [stack L54](stack.tex#L54) |
| [`Flat.Stack.pop_runs`](../frontier/Stack.lean#L58-L63) · [statement](../frontier/Stack.lean#L58-L59) · [proof](../frontier/Stack.lean#L60-L63) | [stack L59](stack.tex#L59) |
| [`Flat.Stack.pushed_away`](../frontier/Stack.lean#L65-L66) · [statement](../frontier/Stack.lean#L65) · [proof](../frontier/Stack.lean#L66) | §21 |
| [`Flat.Stack.Live.mk`](../frontier/Stack.lean#L70) | §21 |
| [`Flat.Stack.Live`](../frontier/Stack.lean#L70-L74) | [stack L24](stack.tex#L24) |
| [`Flat.Stack.Live.casesOn`](../frontier/Stack.lean#L70-L74) | §21 |
| [`Flat.Stack.Live.rec`](../frontier/Stack.lean#L70-L74) | §21 |
| [`Flat.Stack.Live.recOn`](../frontier/Stack.lean#L70-L74) | §21 |
| [`Flat.Stack.Live.bounded`](../frontier/Stack.lean#L71) | §21 |
| [`Flat.Stack.Live.sp`](../frontier/Stack.lean#L72) | §21 |
| [`Flat.Stack.Live.one`](../frontier/Stack.lean#L73) | §21 |
| [`Flat.Stack.Live.cell`](../frontier/Stack.lean#L74) | §21 |
| [`Flat.Stack.live_setup`](../frontier/Stack.lean#L78-L83) · [statement](../frontier/Stack.lean#L78-L79) · [proof](../frontier/Stack.lean#L80-L83) | [stack L51](stack.tex#L51) |
| [`Flat.Stack.Live.supply`](../frontier/Stack.lean#L85-L89) · [statement](../frontier/Stack.lean#L85-L86) · [proof](../frontier/Stack.lean#L87-L89) | [stack L84](stack.tex#L84) |
| [`Flat.Stack.Live.push_entry`](../frontier/Stack.lean#L91-L105) · [statement](../frontier/Stack.lean#L91-L94) · [proof](../frontier/Stack.lean#L95-L105) | [stack L36](stack.tex#L36), [stack L47](stack.tex#L47) |
| [`Flat.Stack.Live.pop_entry`](../frontier/Stack.lean#L107-L119) · [statement](../frontier/Stack.lean#L107-L110) · [proof](../frontier/Stack.lean#L111-L119) | [stack L36](stack.tex#L36), [stack L47](stack.tex#L47) |
| [`Flat.Stack.frames`](../frontier/Stack.lean#L126-L128) | §21 |
| [`Flat.Stack.advance`](../frontier/Stack.lean#L132-L135) | §21 |
| [`Flat.Stack.Macro`](../frontier/Stack.lean#L139-L148) | §21 |
| [`Flat.Stack.advance_spec`](../frontier/Stack.lean#L150-L179) · [statement](../frontier/Stack.lean#L150-L154) · [proof](../frontier/Stack.lean#L155-L179) | [stack L88](stack.tex#L88) |
| [`Flat.Stack.trace`](../frontier/Stack.lean#L182-L185) | §21 |
| [`Flat.Stack.label_trace`](../frontier/Stack.lean#L190-L215) · [statement](../frontier/Stack.lean#L190-L196) · [proof](../frontier/Stack.lean#L197-L215) | [stack L64](stack.tex#L64), [stack L79](stack.tex#L79), [stack L139](stack.tex#L139) |
| [`Flat.Stack.instruction_count`](../frontier/Stack.lean#L219-L225) · [statement](../frontier/Stack.lean#L219-L222) · [proof](../frontier/Stack.lean#L223-L225) | [stack L64](stack.tex#L64), [stack L79](stack.tex#L79) |
| [`Flat.Stack.setupInput`](../frontier/Stack.lean#L229) | [stack L105](stack.tex#L105) |
| [`Flat.Stack.setupInput_runs`](../frontier/Stack.lean#L231-L250) · [statement](../frontier/Stack.lean#L231-L233) · [proof](../frontier/Stack.lean#L234-L250) | [stack L127](stack.tex#L127) |
| [`Flat.Stack.advance_below`](../frontier/Stack.lean#L252-L262) · [statement](../frontier/Stack.lean#L252-L253) · [proof](../frontier/Stack.lean#L254-L262) | [stack L136](stack.tex#L136) |
| [`Flat.Stack.arrays`](../frontier/Stack.lean#L266-L301) · [statement](../frontier/Stack.lean#L266-L273) · [proof](../frontier/Stack.lean#L274-L301) | [stack L116](stack.tex#L116), [stack L126](stack.tex#L126) |
| [`Flat.Stack.packed_room`](../frontier/Stack.lean#L303-L317) · [statement](../frontier/Stack.lean#L303-L306) · [proof](../frontier/Stack.lean#L307-L317) | [stack L131](stack.tex#L131) |
| [`Flat.Stack.packed`](../frontier/Stack.lean#L321-L340) · [statement](../frontier/Stack.lean#L321-L334) · [proof](../frontier/Stack.lean#L335-L340) | [stack L116](stack.tex#L116), [stack L126](stack.tex#L126) |

## [22. First-order control of the recursive search](recursion.tex)

### [RamRecBase](../DFVS/RamRecBase.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.RecControl.Answer`](../DFVS/RamRecBase.lean#L15) | §22 |
| [`Indexed.RecControl.Task.mk`](../DFVS/RamRecBase.lean#L17) | §22 |
| [`Indexed.RecControl.Task.mk.noConfusion`](../DFVS/RamRecBase.lean#L17) | §22 |
| [`Indexed.RecControl.Task`](../DFVS/RamRecBase.lean#L17-L23) | [recursion L20](recursion.tex#L20) |
| [`Indexed.RecControl.Task.casesOn`](../DFVS/RamRecBase.lean#L17-L23) | §22 |
| [`Indexed.RecControl.Task.noConfusion`](../DFVS/RamRecBase.lean#L17-L23) | §22 |
| [`Indexed.RecControl.Task.rec`](../DFVS/RamRecBase.lean#L17-L23) | §22 |
| [`Indexed.RecControl.Task.recOn`](../DFVS/RamRecBase.lean#L17-L23) | §22 |
| [`Indexed.RecControl.Task.ty`](../DFVS/RamRecBase.lean#L18) | §22 |
| [`Indexed.RecControl.Task.eq`](../DFVS/RamRecBase.lean#L19) | §22 |
| [`Indexed.RecControl.Task.d`](../DFVS/RamRecBase.lean#L20) | §22 |
| [`Indexed.RecControl.Task.hd`](../DFVS/RamRecBase.lean#L21) | §22 |
| [`Indexed.RecControl.Task.k`](../DFVS/RamRecBase.lean#L22) | §22 |
| [`Indexed.RecControl.Task.fuel`](../DFVS/RamRecBase.lean#L23) | §22 |
| [`Indexed.RecControl.Parent.mk`](../DFVS/RamRecBase.lean#L25) | §22 |
| [`Indexed.RecControl.Parent.mk.noConfusion`](../DFVS/RamRecBase.lean#L25) | §22 |
| [`Indexed.RecControl.Parent`](../DFVS/RamRecBase.lean#L25-L27) | [recursion L20](recursion.tex#L20) |
| [`Indexed.RecControl.Parent.casesOn`](../DFVS/RamRecBase.lean#L25-L27) | §22 |
| [`Indexed.RecControl.Parent.noConfusion`](../DFVS/RamRecBase.lean#L25-L27) | §22 |
| [`Indexed.RecControl.Parent.rec`](../DFVS/RamRecBase.lean#L25-L27) | §22 |
| [`Indexed.RecControl.Parent.recOn`](../DFVS/RamRecBase.lean#L25-L27) | §22 |
| [`Indexed.RecControl.Parent.task`](../DFVS/RamRecBase.lean#L26) | §22 |
| [`Indexed.RecControl.Parent.plan`](../DFVS/RamRecBase.lean#L27) | §22 |
| [`Indexed.RecControl.Parent.L`](../DFVS/RamRecBase.lean#L29) | §22 |
| [`Indexed.RecControl.Parent.R`](../DFVS/RamRecBase.lean#L30) | §22 |
| [`Indexed.RecControl.Stack`](../DFVS/RamRecBase.lean#L33-L36) | [recursion L28](recursion.tex#L28) |
| [`Indexed.RecControl.Stack.below`](../DFVS/RamRecBase.lean#L33-L36) | §22 |
| [`Indexed.RecControl.Stack.brecOn`](../DFVS/RamRecBase.lean#L33-L36) | §22 |
| [`Indexed.RecControl.Stack.casesOn`](../DFVS/RamRecBase.lean#L33-L36) | §22 |
| [`Indexed.RecControl.Stack.ctorElim`](../DFVS/RamRecBase.lean#L33-L36) | §22 |
| [`Indexed.RecControl.Stack.noConfusion`](../DFVS/RamRecBase.lean#L33-L36) | §22 |
| [`Indexed.RecControl.Stack.rec`](../DFVS/RamRecBase.lean#L33-L36) | §22 |
| [`Indexed.RecControl.Stack.recOn`](../DFVS/RamRecBase.lean#L33-L36) | §22 |
| [`Indexed.RecControl.Stack.base`](../DFVS/RamRecBase.lean#L34) | §22 |
| [`Indexed.RecControl.Stack.base.elim`](../DFVS/RamRecBase.lean#L34) | §22 |
| [`Indexed.RecControl.Stack.left`](../DFVS/RamRecBase.lean#L35) | §22 |
| [`Indexed.RecControl.Stack.left.elim`](../DFVS/RamRecBase.lean#L35) | §22 |
| [`Indexed.RecControl.Stack.left.noConfusion`](../DFVS/RamRecBase.lean#L35) | §22 |
| [`Indexed.RecControl.Stack.right`](../DFVS/RamRecBase.lean#L36) | §22 |
| [`Indexed.RecControl.Stack.right.elim`](../DFVS/RamRecBase.lean#L36) | §22 |
| [`Indexed.RecControl.Stack.right.noConfusion`](../DFVS/RamRecBase.lean#L36) | §22 |
| [`Indexed.RecControl.Machine`](../DFVS/RamRecBase.lean#L38-L41) | [recursion L28](recursion.tex#L28) |
| [`Indexed.RecControl.Machine.casesOn`](../DFVS/RamRecBase.lean#L38-L41) | §22 |
| [`Indexed.RecControl.Machine.ctorElim`](../DFVS/RamRecBase.lean#L38-L41) | §22 |
| [`Indexed.RecControl.Machine.noConfusion`](../DFVS/RamRecBase.lean#L38-L41) | §22 |
| [`Indexed.RecControl.Machine.rec`](../DFVS/RamRecBase.lean#L38-L41) | §22 |
| [`Indexed.RecControl.Machine.recOn`](../DFVS/RamRecBase.lean#L38-L41) | §22 |
| [`Indexed.RecControl.Machine.enter`](../DFVS/RamRecBase.lean#L39) | §22 |
| [`Indexed.RecControl.Machine.enter.elim`](../DFVS/RamRecBase.lean#L39) | §22 |
| [`Indexed.RecControl.Machine.enter.noConfusion`](../DFVS/RamRecBase.lean#L39) | §22 |
| [`Indexed.RecControl.Machine.ret`](../DFVS/RamRecBase.lean#L40) | §22 |
| [`Indexed.RecControl.Machine.ret.elim`](../DFVS/RamRecBase.lean#L40) | §22 |
| [`Indexed.RecControl.Machine.ret.noConfusion`](../DFVS/RamRecBase.lean#L40) | §22 |
| [`Indexed.RecControl.Machine.done`](../DFVS/RamRecBase.lean#L41) | §22 |
| [`Indexed.RecControl.Machine.done.elim`](../DFVS/RamRecBase.lean#L41) | §22 |
| [`Indexed.RecControl.Machine.done.noConfusion`](../DFVS/RamRecBase.lean#L41) | §22 |
| [`Indexed.RecControl.Stack.height`](../DFVS/RamRecBase.lean#L43-L46) | §22 |
| [`Indexed.RecControl.Machine.height`](../DFVS/RamRecBase.lean#L48-L51) | §22 |
| [`Indexed.RecControl.Tag`](../DFVS/RamRecBase.lean#L53-L55) | §22 |
| [`Indexed.RecControl.Tag.casesOn`](../DFVS/RamRecBase.lean#L53-L55) | §22 |
| [`Indexed.RecControl.Tag.ctorElim`](../DFVS/RamRecBase.lean#L53-L55) | §22 |
| [`Indexed.RecControl.Tag.noConfusion`](../DFVS/RamRecBase.lean#L53-L55) | §22 |
| [`Indexed.RecControl.Tag.rec`](../DFVS/RamRecBase.lean#L53-L55) | §22 |
| [`Indexed.RecControl.Tag.recOn`](../DFVS/RamRecBase.lean#L53-L55) | §22 |
| [`Indexed.RecControl.Tag.fork`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.fork.elim`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.halt`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.halt.elim`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.idle`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.idle.elim`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.join`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.join.elim`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.leaf`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.leaf.elim`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.right`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.Tag.right.elim`](../DFVS/RamRecBase.lean#L54) | §22 |
| [`Indexed.RecControl.instDecidableEqTag`](../DFVS/RamRecBase.lean#L55) | §22 |
| [`Indexed.RecControl.instReprTag`](../DFVS/RamRecBase.lean#L55) | §22 |
| [`Indexed.RecControl.instReprTag.repr`](../DFVS/RamRecBase.lean#L55) | §22 |
| [`Indexed.RecControl.Branch`](../DFVS/RamRecBase.lean#L57-L59) | §22 |
| [`Indexed.RecControl.Branch.casesOn`](../DFVS/RamRecBase.lean#L57-L59) | §22 |
| [`Indexed.RecControl.Branch.ctorElim`](../DFVS/RamRecBase.lean#L57-L59) | §22 |
| [`Indexed.RecControl.Branch.noConfusion`](../DFVS/RamRecBase.lean#L57-L59) | §22 |
| [`Indexed.RecControl.Branch.rec`](../DFVS/RamRecBase.lean#L57-L59) | §22 |
| [`Indexed.RecControl.Branch.recOn`](../DFVS/RamRecBase.lean#L57-L59) | §22 |
| [`Indexed.RecControl.Branch.leaf`](../DFVS/RamRecBase.lean#L58) | §22 |
| [`Indexed.RecControl.Branch.leaf.elim`](../DFVS/RamRecBase.lean#L58) | §22 |
| [`Indexed.RecControl.Branch.leaf.noConfusion`](../DFVS/RamRecBase.lean#L58) | §22 |
| [`Indexed.RecControl.Branch.fork`](../DFVS/RamRecBase.lean#L59) | §22 |
| [`Indexed.RecControl.Branch.fork.elim`](../DFVS/RamRecBase.lean#L59) | §22 |
| [`Indexed.RecControl.Branch.fork.noConfusion`](../DFVS/RamRecBase.lean#L59) | §22 |
| [`Indexed.RecControl.Task.split`](../DFVS/RamRecBase.lean#L61-L62) | §22 |
| [`Indexed.RecControl.Task.induce`](../DFVS/RamRecBase.lean#L64-L67) | §22 |
| [`Indexed.RecControl.Task.child`](../DFVS/RamRecBase.lean#L69-L72) | §22 |
| [`Indexed.RecControl.Parent.join`](../DFVS/RamRecBase.lean#L74-L77) | §22 |
| [`Indexed.RecControl.branch`](../DFVS/RamRecBase.lean#L79-L84) | [recursion L44](recursion.tex#L44) |
| [`Indexed.RecControl.resume`](../DFVS/RamRecBase.lean#L86-L89) | [recursion L44](recursion.tex#L44) |
| [`Indexed.RecControl.tick`](../DFVS/RamRecBase.lean#L93-L99) | [recursion L44](recursion.tex#L44) |
| [`Indexed.RecControl.tag`](../DFVS/RamRecBase.lean#L101-L109) | §22 |
| [`Indexed.RecControl.start`](../DFVS/RamRecBase.lean#L111) | §22 |

### [RamRecSafe](../DFVS/RamRecSafe.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.RecControl.fork_bounds`](../DFVS/RamRecSafe.lean#L8-L28) · [statement](../DFVS/RamRecSafe.lean#L8-L12) · [proof](../DFVS/RamRecSafe.lean#L13-L28) | [recursion L191](recursion.tex#L191) |
| [`Indexed.RecControl.Stack.Safe`](../DFVS/RamRecSafe.lean#L30-L36) | §22 |
| [`Indexed.RecControl.Machine.Safe`](../DFVS/RamRecSafe.lean#L38-L41) | [reccontrol L56](reccontrol.tex#L56) |
| [`Indexed.RecControl.Machine.Safe.height`](../DFVS/RamRecSafe.lean#L43-L47) · [statement](../DFVS/RamRecSafe.lean#L43) · [proof](../DFVS/RamRecSafe.lean#L44-L47) | §22 |
| [`Indexed.RecControl.Machine.Safe.advance`](../DFVS/RamRecSafe.lean#L49-L70) · [statement](../DFVS/RamRecSafe.lean#L49) · [proof](../DFVS/RamRecSafe.lean#L50-L70) | [reccontrol L137](reccontrol.tex#L137) |
| [`Indexed.RecControl.safe`](../DFVS/RamRecSafe.lean#L72-L75) · [statement](../DFVS/RamRecSafe.lean#L72) · [proof](../DFVS/RamRecSafe.lean#L73-L75) | [recursion L177](recursion.tex#L177), [recursion L185](recursion.tex#L185) |
| [`Indexed.RecControl.height_bound`](../DFVS/RamRecSafe.lean#L77-L78) · [statement](../DFVS/RamRecSafe.lean#L77-L78) · [proof](../DFVS/RamRecSafe.lean#L78) | §22 |

### [RamRecStorage](../DFVS/RamRecStorage.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.RecControl.Task.child_vol`](../DFVS/RamRecStorage.lean#L14-L21) · [statement](../DFVS/RamRecStorage.lean#L14-L15) · [proof](../DFVS/RamRecStorage.lean#L16-L21) | [recursion L199](recursion.tex#L199) |
| [`Indexed.RecControl.Parent.width`](../DFVS/RamRecStorage.lean#L23) | §22 |
| [`Indexed.RecControl.Parent.cells`](../DFVS/RamRecStorage.lean#L24) | §22 |
| [`Indexed.RecControl.Parent.width_le`](../DFVS/RamRecStorage.lean#L26-L28) · [statement](../DFVS/RamRecStorage.lean#L26) · [proof](../DFVS/RamRecStorage.lean#L27-L28) | §22 |
| [`Indexed.RecControl.Parent.cells_le`](../DFVS/RamRecStorage.lean#L30-L32) · [statement](../DFVS/RamRecStorage.lean#L30) · [proof](../DFVS/RamRecStorage.lean#L31-L32) | §22 |
| [`Indexed.RecControl.Stack.width`](../DFVS/RamRecStorage.lean#L35-L38) | §22 |
| [`Indexed.RecControl.Stack.cells`](../DFVS/RamRecStorage.lean#L40-L43) | §22 |
| [`Indexed.RecControl.Machine.cells`](../DFVS/RamRecStorage.lean#L45-L48) | §22 |
| [`Indexed.RecControl.Stack.Fits`](../DFVS/RamRecStorage.lean#L50-L53) | §22 |
| [`Indexed.RecControl.Machine.Fits`](../DFVS/RamRecStorage.lean#L55-L58) | §22 |
| [`Indexed.RecControl.Machine.Fits.advance`](../DFVS/RamRecStorage.lean#L60-L84) · [statement](../DFVS/RamRecStorage.lean#L60) · [proof](../DFVS/RamRecStorage.lean#L61-L84) | §22 |
| [`Indexed.RecControl.Stack.Fits.width`](../DFVS/RamRecStorage.lean#L86-L92) · [statement](../DFVS/RamRecStorage.lean#L86-L87) · [proof](../DFVS/RamRecStorage.lean#L88-L92) | §22 |
| [`Indexed.RecControl.Stack.Fits.bound`](../DFVS/RamRecStorage.lean#L94-L110) · [statement](../DFVS/RamRecStorage.lean#L94) · [proof](../DFVS/RamRecStorage.lean#L95-L110) | §22 |
| [`Indexed.RecControl.Machine.Fits.bound`](../DFVS/RamRecStorage.lean#L112-L122) · [statement](../DFVS/RamRecStorage.lean#L112-L113) · [proof](../DFVS/RamRecStorage.lean#L114-L122) | §22 |
| [`Indexed.RecControl.fits`](../DFVS/RamRecStorage.lean#L124-L127) · [statement](../DFVS/RamRecStorage.lean#L124) · [proof](../DFVS/RamRecStorage.lean#L125-L127) | [keys L34](keys.tex#L34) |
| [`Indexed.RecControl.resident`](../DFVS/RamRecStorage.lean#L129-L133) · [statement](../DFVS/RamRecStorage.lean#L129-L130) · [proof](../DFVS/RamRecStorage.lean#L131-L133) | [recursion L177](recursion.tex#L177), [recursion L185](recursion.tex#L185) |

### [RamRecTrace](../DFVS/RamRecTrace.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.RecControl.Task.search`](../DFVS/RamRecTrace.lean#L19-L20) | §22 |
| [`Indexed.RecControl.Task.overhead`](../DFVS/RamRecTrace.lean#L23-L28) | §22 |
| [`Indexed.RecControl.Task.prep`](../DFVS/RamRecTrace.lean#L31-L36) | §22 |
| [`Indexed.RecControl.control`](../DFVS/RamRecTrace.lean#L38-L43) | [recursion L79](recursion.tex#L79) |
| [`Indexed.RecControl.pending`](../DFVS/RamRecTrace.lean#L45-L48) (private) | §22 |
| [`Indexed.RecControl.primitive`](../DFVS/RamRecTrace.lean#L50-L53) | [recursion L79](recursion.tex#L79) |
| [`Indexed.RecControl.charge`](../DFVS/RamRecTrace.lean#L55) | §22 |
| [`Indexed.RecControl.task_spec`](../DFVS/RamRecTrace.lean#L57-L82) · [statement](../DFVS/RamRecTrace.lean#L57-L63) · [proof](../DFVS/RamRecTrace.lean#L64-L82) | [recursion L103](recursion.tex#L103), [recursion L110](recursion.tex#L110) |
| [`Indexed.RecControl.Tree`](../DFVS/RamRecTrace.lean#L86-L89) | §22 |
| [`Indexed.RecControl.Tree.below`](../DFVS/RamRecTrace.lean#L86-L89) | §22 |
| [`Indexed.RecControl.Tree.brecOn`](../DFVS/RamRecTrace.lean#L86-L89) | §22 |
| [`Indexed.RecControl.Tree.casesOn`](../DFVS/RamRecTrace.lean#L86-L89) | §22 |
| [`Indexed.RecControl.Tree.ctorElim`](../DFVS/RamRecTrace.lean#L86-L89) | §22 |
| [`Indexed.RecControl.Tree.noConfusion`](../DFVS/RamRecTrace.lean#L86-L89) | §22 |
| [`Indexed.RecControl.Tree.rec`](../DFVS/RamRecTrace.lean#L86-L89) | §22 |
| [`Indexed.RecControl.Tree.recOn`](../DFVS/RamRecTrace.lean#L86-L89) | §22 |
| [`Indexed.RecControl.Tree.leaf`](../DFVS/RamRecTrace.lean#L87) | §22 |
| [`Indexed.RecControl.Tree.leaf.elim`](../DFVS/RamRecTrace.lean#L87) | §22 |
| [`Indexed.RecControl.Tree.fork`](../DFVS/RamRecTrace.lean#L88) | §22 |
| [`Indexed.RecControl.Tree.fork.elim`](../DFVS/RamRecTrace.lean#L88) | §22 |
| [`Indexed.RecControl.Tree.fork.noConfusion`](../DFVS/RamRecTrace.lean#L88) | §22 |
| [`Indexed.RecControl.instReprTree`](../DFVS/RamRecTrace.lean#L89) | §22 |
| [`Indexed.RecControl.instReprTree.repr`](../DFVS/RamRecTrace.lean#L89) | §22 |
| [`Indexed.RecControl.tree`](../DFVS/RamRecTrace.lean#L91-L98) | [recursion L66](recursion.tex#L66) |
| [`Indexed.RecControl.Tree.events`](../DFVS/RamRecTrace.lean#L100-L102) | [recursion L66](recursion.tex#L66) |
| [`Indexed.RecControl.events`](../DFVS/RamRecTrace.lean#L104) | §22 |
| [`Indexed.RecControl.steps`](../DFVS/RamRecTrace.lean#L105) | §22 |
| [`Indexed.RecControl.Trip`](../DFVS/RamRecTrace.lean#L108-L111) | §22 |
| [`Indexed.RecControl.Trip.casesOn`](../DFVS/RamRecTrace.lean#L108-L111) | §22 |
| [`Indexed.RecControl.Trip.rec`](../DFVS/RamRecTrace.lean#L108-L111) | §22 |
| [`Indexed.RecControl.Trip.recOn`](../DFVS/RamRecTrace.lean#L108-L111) | §22 |
| [`Indexed.RecControl.Trip.nil`](../DFVS/RamRecTrace.lean#L109) | §22 |
| [`Indexed.RecControl.Trip.cons`](../DFVS/RamRecTrace.lean#L110-L111) | §22 |
| [`Indexed.RecControl.Trip.append`](../DFVS/RamRecTrace.lean#L113-L119) · [statement](../DFVS/RamRecTrace.lean#L113-L114) · [proof](../DFVS/RamRecTrace.lean#L115-L119) | [recursion L125](recursion.tex#L125) |
| [`Indexed.RecControl.Trip.one`](../DFVS/RamRecTrace.lean#L121-L122) · [statement](../DFVS/RamRecTrace.lean#L121) · [proof](../DFVS/RamRecTrace.lean#L122) | §22 |
| [`Indexed.RecControl.subtree`](../DFVS/RamRecTrace.lean#L127-L154) · [statement](../DFVS/RamRecTrace.lean#L127-L128) · [proof](../DFVS/RamRecTrace.lean#L129-L154) | [recursion L103](recursion.tex#L103), [recursion L110](recursion.tex#L110) |
| [`Indexed.RecControl.trace`](../DFVS/RamRecTrace.lean#L156-L158) | §22 |
| [`Indexed.RecControl.bill`](../DFVS/RamRecTrace.lean#L160-L162) | §22 |
| [`Indexed.RecControl.trip`](../DFVS/RamRecTrace.lean#L164-L166) · [statement](../DFVS/RamRecTrace.lean#L164-L165) · [proof](../DFVS/RamRecTrace.lean#L166) | §22 |
| [`Indexed.RecControl.Trip.run`](../DFVS/RamRecTrace.lean#L171-L174) · [statement](../DFVS/RamRecTrace.lean#L171) · [proof](../DFVS/RamRecTrace.lean#L172-L174) | §22 |
| [`Indexed.RecControl.Trip.tags`](../DFVS/RamRecTrace.lean#L176-L179) · [statement](../DFVS/RamRecTrace.lean#L176) · [proof](../DFVS/RamRecTrace.lean#L177-L179) | §22 |
| [`Indexed.RecControl.Trip.count`](../DFVS/RamRecTrace.lean#L181-L187) · [statement](../DFVS/RamRecTrace.lean#L181-L182) · [proof](../DFVS/RamRecTrace.lean#L183-L187) | §22 |
| [`Indexed.RecControl.Trip.active`](../DFVS/RamRecTrace.lean#L189-L211) (private) · [statement](../DFVS/RamRecTrace.lean#L189-L190) · [proof](../DFVS/RamRecTrace.lean#L191-L211) | §22 |
| [`Indexed.RecControl.trace_eq`](../DFVS/RamRecTrace.lean#L215-L216) · [statement](../DFVS/RamRecTrace.lean#L215) · [proof](../DFVS/RamRecTrace.lean#L216) | §22 |
| [`Indexed.RecControl.exact_count`](../DFVS/RamRecTrace.lean#L218-L220) · [statement](../DFVS/RamRecTrace.lean#L218-L219) · [proof](../DFVS/RamRecTrace.lean#L220) | [reccontrol L148](reccontrol.tex#L148), [recursion L136](recursion.tex#L136), [recursion L146](recursion.tex#L146) |
| [`Indexed.RecControl.steps_eq`](../DFVS/RamRecTrace.lean#L222-L223) · [statement](../DFVS/RamRecTrace.lean#L222) · [proof](../DFVS/RamRecTrace.lean#L223) | §22 |
| [`Indexed.RecControl.steps_le`](../DFVS/RamRecTrace.lean#L225-L229) · [statement](../DFVS/RamRecTrace.lean#L225) · [proof](../DFVS/RamRecTrace.lean#L226-L229) | §22 |
| [`Indexed.RecControl.first`](../DFVS/RamRecTrace.lean#L231-L241) · [statement](../DFVS/RamRecTrace.lean#L231-L233) · [proof](../DFVS/RamRecTrace.lean#L234-L241) | [recursion L136](recursion.tex#L136), [recursion L146](recursion.tex#L146) |

### [RamRecDriver](../DFVS/RamRecDriver.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.RecControl.Stack.remaining`](../DFVS/RamRecDriver.lean#L17-L20) | [recursion L157](recursion.tex#L157) |
| [`Indexed.RecControl.Machine.remaining`](../DFVS/RamRecDriver.lean#L22-L25) | §22 |
| [`Indexed.RecControl.remaining_start`](../DFVS/RamRecDriver.lean#L27) · [statement](../DFVS/RamRecDriver.lean#L27) · [proof](../DFVS/RamRecDriver.lean#L27) | §22 |
| [`Indexed.RecControl.remaining_enter`](../DFVS/RamRecDriver.lean#L29-L38) · [statement](../DFVS/RamRecDriver.lean#L29-L30) · [proof](../DFVS/RamRecDriver.lean#L31-L38) | [recursion L168](recursion.tex#L168) |
| [`Indexed.RecControl.remaining_ret`](../DFVS/RamRecDriver.lean#L40-L43) · [statement](../DFVS/RamRecDriver.lean#L40-L41) · [proof](../DFVS/RamRecDriver.lean#L42-L43) | [recursion L169](recursion.tex#L169) |
| [`Indexed.RecControl.drive`](../DFVS/RamRecDriver.lean#L47-L55) | [recursion L157](recursion.tex#L157) |
| [`Indexed.RecControl.drive_iterate`](../DFVS/RamRecDriver.lean#L57-L70) · [statement](../DFVS/RamRecDriver.lean#L57-L58) · [proof](../DFVS/RamRecDriver.lean#L59-L70) | §22 |
| [`Indexed.RecControl.drive_eq`](../DFVS/RamRecDriver.lean#L72-L74) · [statement](../DFVS/RamRecDriver.lean#L72-L73) · [proof](../DFVS/RamRecDriver.lean#L74) | [recursion L171](recursion.tex#L171) |
| [`Indexed.RecControl.control_le`](../DFVS/RamRecDriver.lean#L77-L87) · [statement](../DFVS/RamRecDriver.lean#L77) · [proof](../DFVS/RamRecDriver.lean#L78-L87) | §22 |
| [`Indexed.RecControl.control_bill`](../DFVS/RamRecDriver.lean#L89-L96) · [statement](../DFVS/RamRecDriver.lean#L89) · [proof](../DFVS/RamRecDriver.lean#L90-L96) | §22 |

### [RamRec](../DFVS/RamRec.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.RecControl.Tree.forks`](../DFVS/RamRec.lean#L18-L20) | §22 |
| [`Indexed.RecControl.Tree.length`](../DFVS/RamRec.lean#L22-L27) · [statement](../DFVS/RamRec.lean#L22) · [proof](../DFVS/RamRec.lean#L23-L27) | §22 |
| [`Indexed.RecControl.steps_forks`](../DFVS/RamRec.lean#L29-L30) · [statement](../DFVS/RamRec.lean#L29) · [proof](../DFVS/RamRec.lean#L30) | [recursion L136](recursion.tex#L136), [recursion L146](recursion.tex#L146) |
| [`Indexed.RecControl.running_charge`](../DFVS/RamRec.lean#L32-L46) (private) · [statement](../DFVS/RamRec.lean#L32-L33) · [proof](../DFVS/RamRec.lean#L34-L46) | §22 |
| [`Indexed.RecControl.running_bound`](../DFVS/RamRec.lean#L48-L61) (private) · [statement](../DFVS/RamRec.lean#L48-L50) · [proof](../DFVS/RamRec.lean#L51-L61) | §22 |
| [`Indexed.RecControl.combined_time`](../DFVS/RamRec.lean#L63-L67) · [statement](../DFVS/RamRec.lean#L63-L64) · [proof](../DFVS/RamRec.lean#L65-L67) | §22 |
| [`Indexed.RecControl.root`](../DFVS/RamRec.lean#L74-L75) | §22 |
| [`Indexed.RecControl.prelude`](../DFVS/RamRec.lean#L77) | §22 |
| [`Indexed.RecControl.solve`](../DFVS/RamRec.lean#L79) | §22 |
| [`Indexed.RecControl.work`](../DFVS/RamRec.lean#L81-L83) | §22 |
| [`Indexed.RecControl.root_fuel`](../DFVS/RamRec.lean#L85-L86) · [statement](../DFVS/RamRec.lean#L85) · [proof](../DFVS/RamRec.lean#L86) | §22 |
| [`Indexed.RecControl.prelude_eq`](../DFVS/RamRec.lean#L89-L91) · [statement](../DFVS/RamRec.lean#L89) · [proof](../DFVS/RamRec.lean#L90-L91) | [recursion L225](recursion.tex#L225) |
| [`Indexed.RecControl.solve_eq`](../DFVS/RamRec.lean#L93-L100) · [statement](../DFVS/RamRec.lean#L93-L96) · [proof](../DFVS/RamRec.lean#L97-L100) | [recursion L209](recursion.tex#L209), [recursion L222](recursion.tex#L222) |
| [`Indexed.RecControl.root_space`](../DFVS/RamRec.lean#L102-L107) · [statement](../DFVS/RamRec.lean#L102-L105) · [proof](../DFVS/RamRec.lean#L106-L107) | [recursion L177](recursion.tex#L177), [recursion L185](recursion.tex#L185) |
| [`Indexed.RecControl.solve_spec`](../DFVS/RamRec.lean#L111-L128) · [statement](../DFVS/RamRec.lean#L111-L116) · [proof](../DFVS/RamRec.lean#L117-L128) | [recursion L209](recursion.tex#L209), [recursion L222](recursion.tex#L222) |

### [Control](../frontier/Control.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Control.program`](../frontier/Control.lean#L25-L48) | [reccontrol L9](reccontrol.tex#L9) |
| [`Flat.Control.length`](../frontier/Control.lean#L50) · [statement](../frontier/Control.lean#L50) · [proof](../frontier/Control.lean#L50) | §22 |
| [`Flat.Control.deterministic`](../frontier/Control.lean#L52-L54) · [statement](../frontier/Control.lean#L52) · [proof](../frontier/Control.lean#L53-L54) | §22 |
| [`Flat.Control.Bank.mk`](../frontier/Control.lean#L57) | §22 |
| [`Flat.Control.Bank.mk.noConfusion`](../frontier/Control.lean#L57) | §22 |
| [`Flat.Control.Bank`](../frontier/Control.lean#L57-L68) | §22 |
| [`Flat.Control.Bank.casesOn`](../frontier/Control.lean#L57-L68) | §22 |
| [`Flat.Control.Bank.noConfusion`](../frontier/Control.lean#L57-L68) | §22 |
| [`Flat.Control.Bank.rec`](../frontier/Control.lean#L57-L68) | §22 |
| [`Flat.Control.Bank.recOn`](../frontier/Control.lean#L57-L68) | §22 |
| [`Flat.Control.Bank.mem`](../frontier/Control.lean#L58) | §22 |
| [`Flat.Control.Bank.sp`](../frontier/Control.lean#L59) | §22 |
| [`Flat.Control.Bank.k`](../frontier/Control.lean#L60) | §22 |
| [`Flat.Control.Bank.fuel`](../frontier/Control.lean#L61) | §22 |
| [`Flat.Control.Bank.empty`](../frontier/Control.lean#L62) | §22 |
| [`Flat.Control.Bank.ans`](../frontier/Control.lean#L63) | §22 |
| [`Flat.Control.Bank.flag`](../frontier/Control.lean#L64) | §22 |
| [`Flat.Control.Bank.a`](../frontier/Control.lean#L65) | §22 |
| [`Flat.Control.Bank.b`](../frontier/Control.lean#L66) | §22 |
| [`Flat.Control.Bank.cur`](../frontier/Control.lean#L67) | §22 |
| [`Flat.Control.Bank.link`](../frontier/Control.lean#L68) | §22 |
| [`Flat.Control.Bank.data`](../frontier/Control.lean#L70-L71) | §22 |
| [`Flat.Control.Bank.set`](../frontier/Control.lean#L73-L85) | §22 |
| [`Flat.Control.Bank.set_data`](../frontier/Control.lean#L87-L92) · [statement](../frontier/Control.lean#L87-L88) · [proof](../frontier/Control.lean#L89-L92) | §22 |
| [`Flat.Control.Run`](../frontier/Control.lean#L96-L97) | §22 |
| [`Flat.Control.jump`](../frontier/Control.lean#L99-L101) (private) · [statement](../frontier/Control.lean#L99-L100) · [proof](../frontier/Control.lean#L101) | §22 |
| [`Flat.Control.yes`](../frontier/Control.lean#L103-L107) (private) · [statement](../frontier/Control.lean#L103-L104) · [proof](../frontier/Control.lean#L105-L107) | §22 |
| [`Flat.Control.no`](../frontier/Control.lean#L109-L113) (private) · [statement](../frontier/Control.lean#L109-L110) · [proof](../frontier/Control.lean#L111-L113) | §22 |
| [`Flat.Control.copy`](../frontier/Control.lean#L115-L119) (private) · [statement](../frontier/Control.lean#L115-L117) · [proof](../frontier/Control.lean#L118-L119) | §22 |
| [`Flat.Control.store`](../frontier/Control.lean#L121-L124) (private) · [statement](../frontier/Control.lean#L121-L123) · [proof](../frontier/Control.lean#L124) | §22 |
| [`Flat.Control.write`](../frontier/Control.lean#L126-L130) (private) · [statement](../frontier/Control.lean#L126-L128) · [proof](../frontier/Control.lean#L129-L130) | §22 |
| [`Flat.Control.load`](../frontier/Control.lean#L132-L137) (private) · [statement](../frontier/Control.lean#L132-L134) · [proof](../frontier/Control.lean#L135-L137) | §22 |
| [`Flat.Control.arith`](../frontier/Control.lean#L139-L145) (private) · [statement](../frontier/Control.lean#L139-L142) · [proof](../frontier/Control.lean#L143-L145) | §22 |
| [`Flat.Control.no_fuel`](../frontier/Control.lean#L148-L153) (private) · [statement](../frontier/Control.lean#L148-L149) · [proof](../frontier/Control.lean#L150-L153) | §22 |
| [`Flat.Control.empty`](../frontier/Control.lean#L155-L161) (private) · [statement](../frontier/Control.lean#L155-L156) · [proof](../frontier/Control.lean#L157-L161) | §22 |
| [`Flat.Control.offer`](../frontier/Control.lean#L163-L167) (private) · [statement](../frontier/Control.lean#L163-L164) · [proof](../frontier/Control.lean#L165-L167) | §22 |
| [`Flat.Control.failed`](../frontier/Control.lean#L169-L175) (private) · [statement](../frontier/Control.lean#L169-L170) · [proof](../frontier/Control.lean#L171-L175) | §22 |
| [`Flat.Control.saved`](../frontier/Control.lean#L179-L185) | §22 |
| [`Flat.Control.descend`](../frontier/Control.lean#L187-L188) | §22 |
| [`Flat.Control.fork`](../frontier/Control.lean#L190-L211) (private) · [statement](../frontier/Control.lean#L190-L191) · [proof](../frontier/Control.lean#L192-L211) | §22 |
| [`Flat.Control.Frame.mk`](../frontier/Control.lean#L216) | §22 |
| [`Flat.Control.Frame`](../frontier/Control.lean#L216-L222) | [reccontrol L23](reccontrol.tex#L23) |
| [`Flat.Control.Frame.casesOn`](../frontier/Control.lean#L216-L222) | §22 |
| [`Flat.Control.Frame.rec`](../frontier/Control.lean#L216-L222) | §22 |
| [`Flat.Control.Frame.recOn`](../frontier/Control.lean#L216-L222) | §22 |
| [`Flat.Control.Frame.budget`](../frontier/Control.lean#L217) | §22 |
| [`Flat.Control.Frame.fuel`](../frontier/Control.lean#L218) | §22 |
| [`Flat.Control.Frame.child`](../frontier/Control.lean#L219) | §22 |
| [`Flat.Control.Frame.aux`](../frontier/Control.lean#L220) | §22 |
| [`Flat.Control.Frame.tag`](../frontier/Control.lean#L221) | §22 |
| [`Flat.Control.Frame.link`](../frontier/Control.lean#L222) | §22 |
| [`Flat.Control.no_parent`](../frontier/Control.lean#L226-L228) (private) · [statement](../frontier/Control.lean#L226) · [proof](../frontier/Control.lean#L227-L228) | §22 |
| [`Flat.Control.inspect`](../frontier/Control.lean#L230-L231) | §22 |
| [`Flat.Control.parent`](../frontier/Control.lean#L233-L243) (private) · [statement](../frontier/Control.lean#L233-L234) · [proof](../frontier/Control.lean#L235-L243) | §22 |
| [`Flat.Control.switch`](../frontier/Control.lean#L245-L248) | §22 |
| [`Flat.Control.sibling_tail`](../frontier/Control.lean#L250-L261) (private) · [statement](../frontier/Control.lean#L250-L253) · [proof](../frontier/Control.lean#L254-L261) | §22 |
| [`Flat.Control.sibling`](../frontier/Control.lean#L263-L276) (private) · [statement](../frontier/Control.lean#L263-L264) · [proof](../frontier/Control.lean#L265-L276) | §22 |
| [`Flat.Control.pop`](../frontier/Control.lean#L278-L279) | §22 |
| [`Flat.Control.returning`](../frontier/Control.lean#L281-L290) (private) · [statement](../frontier/Control.lean#L281-L282) · [proof](../frontier/Control.lean#L283-L290) | §22 |
| [`Flat.Control.join_return`](../frontier/Control.lean#L292-L294) (private) · [statement](../frontier/Control.lean#L292) · [proof](../frontier/Control.lean#L293-L294) | §22 |
| [`Flat.Control.flag`](../frontier/Control.lean#L299) | §22 |
| [`Flat.Control.test`](../frontier/Control.lean#L300) | §22 |
| [`Flat.Control.bit_fit`](../frontier/Control.lean#L302-L305) (private) · [statement](../frontier/Control.lean#L302) · [proof](../frontier/Control.lean#L303-L305) | §22 |
| [`Flat.Control.Objects`](../frontier/Control.lean#L311-L313) | §22 |
| [`Flat.Control.Objects.casesOn`](../frontier/Control.lean#L311-L313) | §22 |
| [`Flat.Control.Objects.ctorElim`](../frontier/Control.lean#L311-L313) | §22 |
| [`Flat.Control.Objects.noConfusion`](../frontier/Control.lean#L311-L313) | §22 |
| [`Flat.Control.Objects.rec`](../frontier/Control.lean#L311-L313) | §22 |
| [`Flat.Control.Objects.recOn`](../frontier/Control.lean#L311-L313) | §22 |
| [`Flat.Control.Objects.pending`](../frontier/Control.lean#L312) | §22 |
| [`Flat.Control.Objects.pending.elim`](../frontier/Control.lean#L312) | §22 |
| [`Flat.Control.Objects.pending.noConfusion`](../frontier/Control.lean#L312) | §22 |
| [`Flat.Control.Objects.answered`](../frontier/Control.lean#L313) | §22 |
| [`Flat.Control.Objects.answered.elim`](../frontier/Control.lean#L313) | §22 |
| [`Flat.Control.Objects.answered.noConfusion`](../frontier/Control.lean#L313) | §22 |
| [`Flat.Control.waiting`](../frontier/Control.lean#L315-L316) | §22 |
| [`Flat.Control.completed`](../frontier/Control.lean#L318-L319) | §22 |
| [`Flat.Control.arena`](../frontier/Control.lean#L321-L324) | [reccontrol L23](reccontrol.tex#L23) |
| [`Flat.Control.arena_free`](../frontier/Control.lean#L326-L336) · [statement](../frontier/Control.lean#L326) · [proof](../frontier/Control.lean#L327-L336) | [reccontrol L88](reccontrol.tex#L88) |
| [`Flat.Control.Packed`](../frontier/Control.lean#L339-L345) | [reccontrol L41](reccontrol.tex#L41) |
| [`Flat.Control.Frame.agree`](../frontier/Control.lean#L347-L355) · [statement](../frontier/Control.lean#L347-L348) · [proof](../frontier/Control.lean#L349-L355) | §22 |
| [`Flat.Control.Packed.agree`](../frontier/Control.lean#L357-L367) · [statement](../frontier/Control.lean#L357-L358) · [proof](../frontier/Control.lean#L359-L367) | §22 |
| [`Flat.Control.save_frame`](../frontier/Control.lean#L369-L370) · [statement](../frontier/Control.lean#L369) · [proof](../frontier/Control.lean#L370) | §22 |
| [`Flat.Control.save_lower`](../frontier/Control.lean#L372-L374) · [statement](../frontier/Control.lean#L372) · [proof](../frontier/Control.lean#L373-L374) | [reccontrol L87](reccontrol.tex#L87) |
| [`Flat.Control.switch_frame`](../frontier/Control.lean#L376-L378) · [statement](../frontier/Control.lean#L376-L377) · [proof](../frontier/Control.lean#L378) | §22 |
| [`Flat.Control.switch_lower`](../frontier/Control.lean#L380-L383) · [statement](../frontier/Control.lean#L380-L381) · [proof](../frontier/Control.lean#L382-L383) | §22 |
| [`Flat.Control.pc`](../frontier/Control.lean#L385-L388) | §22 |
| [`Flat.Control.Rep`](../frontier/Control.lean#L390-L395) | [reccontrol L41](reccontrol.tex#L41) |
| [`Flat.Control.prepare`](../frontier/Control.lean#L400-L408) | [reccontrol L15](reccontrol.tex#L15) |
| [`Flat.Control.answer`](../frontier/Control.lean#L410-L411) | [reccontrol L17](reccontrol.tex#L17) |
| [`Flat.Control.Bank.bounded`](../frontier/Control.lean#L413-L416) (private) · [statement](../frontier/Control.lean#L413-L414) · [proof](../frontier/Control.lean#L415-L416) | §22 |
| [`Flat.Control.prepare_fit`](../frontier/Control.lean#L418-L431) (private) · [statement](../frontier/Control.lean#L418-L420) · [proof](../frontier/Control.lean#L421-L431) | §22 |
| [`Flat.Control.answer_fit`](../frontier/Control.lean#L433-L435) (private) · [statement](../frontier/Control.lean#L433-L434) · [proof](../frontier/Control.lean#L435) | §22 |
| [`Flat.Control.Segment`](../frontier/Control.lean#L440-L463) | [reccontrol L9](reccontrol.tex#L9) |
| [`Flat.Control.Segment.casesOn`](../frontier/Control.lean#L440-L463) | §22 |
| [`Flat.Control.Segment.rec`](../frontier/Control.lean#L440-L463) | §22 |
| [`Flat.Control.Segment.recOn`](../frontier/Control.lean#L440-L463) | §22 |
| [`Flat.Control.Segment.leaf`](../frontier/Control.lean#L441-L443) | §22 |
| [`Flat.Control.Segment.split`](../frontier/Control.lean#L444-L448) | §22 |
| [`Flat.Control.Segment.right`](../frontier/Control.lean#L449-L453) | §22 |
| [`Flat.Control.Segment.join`](../frontier/Control.lean#L454-L460) | §22 |
| [`Flat.Control.Segment.finish`](../frontier/Control.lean#L461-L462) | §22 |
| [`Flat.Control.Segment.idle`](../frontier/Control.lean#L463) | §22 |
| [`Flat.Control.width`](../frontier/Control.lean#L467) | §22 |
| [`Flat.Control.width_fit`](../frontier/Control.lean#L469-L470) · [statement](../frontier/Control.lean#L469) · [proof](../frontier/Control.lean#L470) | §22 |
| [`Flat.Control.cycles`](../frontier/Control.lean#L477-L486) | §22 |
| [`Flat.Control.Protected`](../frontier/Control.lean#L489) | §22 |
| [`Flat.Control.entering`](../frontier/Control.lean#L491-L544) (private) · [statement](../frontier/Control.lean#L491-L494) · [proof](../frontier/Control.lean#L495-L544) | [reccontrol L76](reccontrol.tex#L76) |
| [`Flat.Control.advance`](../frontier/Control.lean#L546-L578) · [statement](../frontier/Control.lean#L546-L547) · [proof](../frontier/Control.lean#L548-L578) | [reccontrol L53](reccontrol.tex#L53), [reccontrol L76](reccontrol.tex#L76) |
| [`Flat.Control.Journey`](../frontier/Control.lean#L584-L590) | [reccontrol L139](reccontrol.tex#L139) |
| [`Flat.Control.Journey.casesOn`](../frontier/Control.lean#L584-L590) | §22 |
| [`Flat.Control.Journey.rec`](../frontier/Control.lean#L584-L590) | §22 |
| [`Flat.Control.Journey.recOn`](../frontier/Control.lean#L584-L590) | §22 |
| [`Flat.Control.Journey.nil`](../frontier/Control.lean#L585-L586) | §22 |
| [`Flat.Control.Journey.cons`](../frontier/Control.lean#L587-L590) | §22 |
| [`Flat.Control.lower`](../frontier/Control.lean#L592-L601) · [statement](../frontier/Control.lean#L592-L595) · [proof](../frontier/Control.lean#L596-L601) | [reccontrol L134](reccontrol.tex#L134) |
| [`Flat.Control.Journey.boundary`](../frontier/Control.lean#L605-L623) · [statement](../frontier/Control.lean#L605-L607) · [proof](../frontier/Control.lean#L608-L623) | [reccontrol L142](reccontrol.tex#L142) |
| [`Flat.Control.initial`](../frontier/Control.lean#L625-L626) | [initcontrol L26](initcontrol.tex#L26) |
| [`Flat.Control.initial_rep`](../frontier/Control.lean#L628-L642) · [statement](../frontier/Control.lean#L628-L630) · [proof](../frontier/Control.lean#L631-L642) | [reccontrol L50](reccontrol.tex#L50) |
| [`Flat.Control.reserve`](../frontier/Control.lean#L644-L646) (private) | §22 |
| [`Flat.Control.event_bound`](../frontier/Control.lean#L648-L661) (private) · [statement](../frontier/Control.lean#L648-L649) · [proof](../frontier/Control.lean#L650-L661) | §22 |
| [`Flat.Control.total_bound`](../frontier/Control.lean#L663-L671) · [statement](../frontier/Control.lean#L663-L664) · [proof](../frontier/Control.lean#L665-L671) | §22 |
| [`Flat.Control.instructions`](../frontier/Control.lean#L673) | §22 |
| [`Flat.Control.external`](../frontier/Control.lean#L674) | §22 |
| [`Flat.Control.accounting`](../frontier/Control.lean#L676-L683) · [statement](../frontier/Control.lean#L676-L677) · [proof](../frontier/Control.lean#L678-L683) | [reccontrol L155](reccontrol.tex#L155), [schedule L139](schedule.tex#L139) |
| [`Flat.Control.controller`](../frontier/Control.lean#L687-L696) · [statement](../frontier/Control.lean#L687-L692) · [proof](../frontier/Control.lean#L693-L696) | [reccontrol L114](reccontrol.tex#L114), [reccontrol L134](reccontrol.tex#L134) |
| [`Flat.Control.overhead`](../frontier/Control.lean#L699-L704) · [statement](../frontier/Control.lean#L699-L700) · [proof](../frontier/Control.lean#L701-L704) | [reccontrol L155](reccontrol.tex#L155) |
| [`Flat.Control.cost`](../frontier/Control.lean#L709-L711) | §22 |
| [`Flat.Control.cost_le`](../frontier/Control.lean#L713-L716) · [statement](../frontier/Control.lean#L713) · [proof](../frontier/Control.lean#L714-L716) | [reccontrol L157](reccontrol.tex#L157) |
| [`Flat.Control.log_width`](../frontier/Control.lean#L718-L728) · [statement](../frontier/Control.lean#L718-L719) · [proof](../frontier/Control.lean#L720-L728) | [reccontrol L144](reccontrol.tex#L144) |
| [`Flat.Control.root_spec`](../frontier/Control.lean#L734-L747) · [statement](../frontier/Control.lean#L734-L742) · [proof](../frontier/Control.lean#L743-L747) | §22 |
| [`Flat.Control.clipped_spec`](../frontier/Control.lean#L751-L769) · [statement](../frontier/Control.lean#L751-L762) · [proof](../frontier/Control.lean#L763-L769) | [reccontrol L114](reccontrol.tex#L114), [reccontrol L134](reccontrol.tex#L134) |

### [InitControl](../frontier/InitControl.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.InitControl.setup`](../frontier/InitControl.lean#L15-L19) | [initcontrol L38](initcontrol.tex#L38) |
| [`Flat.InitControl.move`](../frontier/InitControl.lean#L21-L24) | §22 |
| [`Flat.InitControl.program`](../frontier/InitControl.lean#L26) | [initcontrol L52](initcontrol.tex#L52) |
| [`Flat.InitControl.length`](../frontier/InitControl.lean#L28) · [statement](../frontier/InitControl.lean#L28) · [proof](../frontier/InitControl.lean#L28) | §22 |
| [`Flat.InitControl.shift`](../frontier/InitControl.lean#L30) | §22 |
| [`Flat.InitControl.liftOutcome`](../frontier/InitControl.lean#L32-L35) | §22 |
| [`Flat.InitControl.fetch`](../frontier/InitControl.lean#L37-L39) · [statement](../frontier/InitControl.lean#L37) · [proof](../frontier/InitControl.lean#L38-L39) | §22 |
| [`Flat.InitControl.relocated_step`](../frontier/InitControl.lean#L41-L50) · [statement](../frontier/InitControl.lean#L41-L42) · [proof](../frontier/InitControl.lean#L43-L50) | [initcontrol L81](initcontrol.tex#L81) |
| [`Flat.InitControl.relocate`](../frontier/InitControl.lean#L54-L62) · [statement](../frontier/InitControl.lean#L54-L55) · [proof](../frontier/InitControl.lean#L56-L62) | [initcontrol L81](initcontrol.tex#L81) |
| [`Flat.InitControl.Path`](../frontier/InitControl.lean#L67-L75) | [initcontrol L52](initcontrol.tex#L52) |
| [`Flat.InitControl.Path.casesOn`](../frontier/InitControl.lean#L67-L75) | §22 |
| [`Flat.InitControl.Path.rec`](../frontier/InitControl.lean#L67-L75) | §22 |
| [`Flat.InitControl.Path.recOn`](../frontier/InitControl.lean#L67-L75) | §22 |
| [`Flat.InitControl.Path.run`](../frontier/InitControl.lean#L68) | §22 |
| [`Flat.InitControl.Path.split`](../frontier/InitControl.lean#L69-L71) | §22 |
| [`Flat.InitControl.Path.join`](../frontier/InitControl.lean#L72-L73) | §22 |
| [`Flat.InitControl.Path.trans`](../frontier/InitControl.lean#L74-L75) | §22 |
| [`Flat.InitControl.point`](../frontier/InitControl.lean#L79) | §22 |
| [`Flat.InitControl.segment`](../frontier/InitControl.lean#L81-L103) · [statement](../frontier/InitControl.lean#L81-L82) · [proof](../frontier/InitControl.lean#L83-L103) | §22 |
| [`Flat.InitControl.journey`](../frontier/InitControl.lean#L105-L109) · [statement](../frontier/InitControl.lean#L105-L106) · [proof](../frontier/InitControl.lean#L107-L109) | [initcontrol L86](initcontrol.tex#L86) |
| [`Flat.InitControl.fuel`](../frontier/InitControl.lean#L114) | §22 |
| [`Flat.InitControl.startArcs`](../frontier/InitControl.lean#L115) | §22 |
| [`Flat.InitControl.width`](../frontier/InitControl.lean#L116) | §22 |
| [`Flat.InitControl.endpoints`](../frontier/InitControl.lean#L118-L120) | §22 |
| [`Flat.InitControl.input`](../frontier/InitControl.lean#L122-L124) | [initcontrol L12](initcontrol.tex#L12) |
| [`Flat.InitControl.endpoints_length`](../frontier/InitControl.lean#L126-L130) · [statement](../frontier/InitControl.lean#L126-L127) · [proof](../frontier/InitControl.lean#L128-L130) | §22 |
| [`Flat.InitControl.input_length`](../frontier/InitControl.lean#L132-L136) · [statement](../frontier/InitControl.lean#L132-L133) · [proof](../frontier/InitControl.lean#L134-L136) | [initcontrol L36](initcontrol.tex#L36) |
| [`Flat.InitControl.fits`](../frontier/InitControl.lean#L138-L143) · [statement](../frontier/InitControl.lean#L138) · [proof](../frontier/InitControl.lean#L139-L143) | §22 |
| [`Flat.InitControl.fits_control`](../frontier/InitControl.lean#L145-L149) · [statement](../frontier/InitControl.lean#L145-L146) · [proof](../frontier/InitControl.lean#L147-L149) | [initcontrol L35](initcontrol.tex#L35) |
| [`Flat.InitControl.input_fits`](../frontier/InitControl.lean#L151-L177) · [statement](../frontier/InitControl.lean#L151-L152) · [proof](../frontier/InitControl.lean#L153-L177) | [initcontrol L23](initcontrol.tex#L23), [initcontrol L31](initcontrol.tex#L31) |
| [`Flat.InitControl.memory`](../frontier/InitControl.lean#L179-L180) | §22 |
| [`Flat.InitControl.endpoint_at`](../frontier/InitControl.lean#L182-L192) · [statement](../frontier/InitControl.lean#L182-L183) · [proof](../frontier/InitControl.lean#L184-L192) | §22 |
| [`Flat.InitControl.count`](../frontier/InitControl.lean#L196) | §22 |
| [`Flat.InitControl.regs`](../frontier/InitControl.lean#L198-L199) | §22 |
| [`Flat.InitControl.assign`](../frontier/InitControl.lean#L201-L205) (private) · [statement](../frontier/InitControl.lean#L201-L204) · [proof](../frontier/InitControl.lean#L205) | §22 |
| [`Flat.InitControl.get`](../frontier/InitControl.lean#L207-L212) (private) · [statement](../frontier/InitControl.lean#L207-L210) · [proof](../frontier/InitControl.lean#L211-L212) | §22 |
| [`Flat.InitControl.add`](../frontier/InitControl.lean#L214-L220) (private) · [statement](../frontier/InitControl.lean#L214-L218) · [proof](../frontier/InitControl.lean#L219-L220) | §22 |
| [`Flat.InitControl.last`](../frontier/InitControl.lean#L222-L225) (private) · [statement](../frontier/InitControl.lean#L222-L223) · [proof](../frontier/InitControl.lean#L224-L225) | §22 |
| [`Flat.InitControl.finish`](../frontier/InitControl.lean#L227-L242) (private) · [statement](../frontier/InitControl.lean#L227-L230) · [proof](../frontier/InitControl.lean#L231-L242) | §22 |
| [`Flat.InitControl.select`](../frontier/InitControl.lean#L244-L247) (private) · [statement](../frontier/InitControl.lean#L244-L246) · [proof](../frontier/InitControl.lean#L247) | §22 |
| [`Flat.InitControl.setup_runs`](../frontier/InitControl.lean#L249-L281) · [statement](../frontier/InitControl.lean#L249-L252) · [proof](../frontier/InitControl.lean#L253-L281) | [raw L26](raw.tex#L26) |
| [`Flat.InitControl.graph`](../frontier/InitControl.lean#L286) | [initcontrol L7](initcontrol.tex#L7) |
| [`Flat.InitControl.valid`](../frontier/InitControl.lean#L288-L289) · [statement](../frontier/InitControl.lean#L288) · [proof](../frontier/InitControl.lean#L289) | §22 |
| [`Flat.InitControl.task`](../frontier/InitControl.lean#L293) | §22 |
| [`Flat.InitControl.task_fuel`](../frontier/InitControl.lean#L295-L297) · [statement](../frontier/InitControl.lean#L295) · [proof](../frontier/InitControl.lean#L296-L297) | [initcontrol L48](initcontrol.tex#L48) |
| [`Flat.InitControl.task_test`](../frontier/InitControl.lean#L299-L305) · [statement](../frontier/InitControl.lean#L299-L300) · [proof](../frontier/InitControl.lean#L301-L305) | [initcontrol L49](initcontrol.tex#L49) |
| [`Flat.InitControl.bank`](../frontier/InitControl.lean#L307) | §22 |
| [`Flat.InitControl.boot`](../frontier/InitControl.lean#L309-L317) · [statement](../frontier/InitControl.lean#L309-L310) · [proof](../frontier/InitControl.lean#L311-L317) | [initcontrol L23](initcontrol.tex#L23), [initcontrol L31](initcontrol.tex#L31) |
| [`Flat.InitControl.control_fits`](../frontier/InitControl.lean#L319-L322) · [statement](../frontier/InitControl.lean#L319-L320) · [proof](../frontier/InitControl.lean#L321-L322) | §22 |
| [`Flat.InitControl.bank_rep`](../frontier/InitControl.lean#L324-L326) · [statement](../frontier/InitControl.lean#L324-L325) · [proof](../frontier/InitControl.lean#L326) | §22 |
| [`Flat.InitControl.first_port`](../frontier/InitControl.lean#L329-L343) · [statement](../frontier/InitControl.lean#L329-L330) · [proof](../frontier/InitControl.lean#L331-L343) | [initcontrol L89](initcontrol.tex#L89) |
| [`Flat.InitControl.endpoints_pair`](../frontier/InitControl.lean#L345-L355) · [statement](../frontier/InitControl.lean#L345-L347) · [proof](../frontier/InitControl.lean#L348-L355) | §22 |
| [`Flat.InitControl.Pairs`](../frontier/InitControl.lean#L359-L362) | [initcontrol L12](initcontrol.tex#L12) |
| [`Flat.InitControl.pairs`](../frontier/InitControl.lean#L364-L367) · [statement](../frontier/InitControl.lean#L364) · [proof](../frontier/InitControl.lean#L365-L367) | [initcontrol L97](initcontrol.tex#L97) |
| [`Flat.InitControl.preserved`](../frontier/InitControl.lean#L369-L379) · [statement](../frontier/InitControl.lean#L369-L372) · [proof](../frontier/InitControl.lean#L373-L379) | [initcontrol L97](initcontrol.tex#L97) |
| [`Flat.InitControl.cost`](../frontier/InitControl.lean#L384-L385) | §22 |
| [`Flat.InitControl.cost_le`](../frontier/InitControl.lean#L387-L394) · [statement](../frontier/InitControl.lean#L387-L388) · [proof](../frontier/InitControl.lean#L389-L394) | [initcontrol L105](initcontrol.tex#L105) |
| [`Flat.InitControl.run`](../frontier/InitControl.lean#L398-L413) · [statement](../frontier/InitControl.lean#L398-L405) · [proof](../frontier/InitControl.lean#L406-L413) | [initcontrol L61](initcontrol.tex#L61), [initcontrol L74](initcontrol.tex#L74) |
| [`Flat.InitControl.spec`](../frontier/InitControl.lean#L415-L433) · [statement](../frontier/InitControl.lean#L415-L419) · [proof](../frontier/InitControl.lean#L420-L433) | [initcontrol L61](initcontrol.tex#L61), [initcontrol L74](initcontrol.tex#L74), [schedule L134](schedule.tex#L134) |
| [`Flat.InitControl.empty_graph`](../frontier/InitControl.lean#L437-L468) · [statement](../frontier/InitControl.lean#L437-L438) · [proof](../frontier/InitControl.lean#L439-L468) | [initcontrol L92](initcontrol.tex#L92) |

### [Induce](../frontier/Induce.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Induce.program`](../frontier/Induce.lean#L20-L30) | §22 |
| [`Flat.Induce.fixed`](../frontier/Induce.lean#L32-L35) · [statement](../frontier/Induce.lean#L32) · [proof](../frontier/Induce.lean#L33-L35) | [induce L34](induce.tex#L34) |
| [`Flat.Induce.Mem`](../frontier/Induce.lean#L37) | §22 |
| [`Flat.Induce.Bank.mk`](../frontier/Induce.lean#L39) | §22 |
| [`Flat.Induce.Bank.mk.noConfusion`](../frontier/Induce.lean#L39) | §22 |
| [`Flat.Induce.Bank`](../frontier/Induce.lean#L39-L50) | §22 |
| [`Flat.Induce.Bank.casesOn`](../frontier/Induce.lean#L39-L50) | §22 |
| [`Flat.Induce.Bank.noConfusion`](../frontier/Induce.lean#L39-L50) | §22 |
| [`Flat.Induce.Bank.rec`](../frontier/Induce.lean#L39-L50) | §22 |
| [`Flat.Induce.Bank.recOn`](../frontier/Induce.lean#L39-L50) | §22 |
| [`Flat.Induce.Bank.mem`](../frontier/Induce.lean#L40) | §22 |
| [`Flat.Induce.Bank.i`](../frontier/Induce.lean#L41) | §22 |
| [`Flat.Induce.Bank.e`](../frontier/Induce.lean#L42) | §22 |
| [`Flat.Induce.Bank.f`](../frontier/Induce.lean#L43) | §22 |
| [`Flat.Induce.Bank.j`](../frontier/Induce.lean#L44) | §22 |
| [`Flat.Induce.Bank.phase`](../frontier/Induce.lean#L45) | §22 |
| [`Flat.Induce.Bank.mid`](../frontier/Induce.lean#L46) | §22 |
| [`Flat.Induce.Bank.x`](../frontier/Induce.lean#L47) | §22 |
| [`Flat.Induce.Bank.y`](../frontier/Induce.lean#L48) | §22 |
| [`Flat.Induce.Bank.t`](../frontier/Induce.lean#L49) | §22 |
| [`Flat.Induce.Bank.h`](../frontier/Induce.lean#L50) | §22 |
| [`Flat.Induce.Bank.data`](../frontier/Induce.lean#L52-L53) | §22 |
| [`Flat.Induce.Bank.put`](../frontier/Induce.lean#L55-L65) (private) | §22 |
| [`Flat.Induce.Bank.set`](../frontier/Induce.lean#L67-L73) (private) · [statement](../frontier/Induce.lean#L67-L69) · [proof](../frontier/Induce.lean#L70-L73) | §22 |
| [`Flat.Induce.Run`](../frontier/Induce.lean#L75-L76) | §22 |
| [`Flat.Induce.jump`](../frontier/Induce.lean#L80-L82) (private) · [statement](../frontier/Induce.lean#L80-L81) · [proof](../frontier/Induce.lean#L82) | §22 |
| [`Flat.Induce.test`](../frontier/Induce.lean#L84-L88) (private) · [statement](../frontier/Induce.lean#L84-L85) · [proof](../frontier/Induce.lean#L86-L88) | §22 |
| [`Flat.Induce.skip`](../frontier/Induce.lean#L90-L94) (private) · [statement](../frontier/Induce.lean#L90-L91) · [proof](../frontier/Induce.lean#L92-L94) | §22 |
| [`Flat.Induce.load`](../frontier/Induce.lean#L96-L101) (private) · [statement](../frontier/Induce.lean#L96-L98) · [proof](../frontier/Induce.lean#L99-L101) | §22 |
| [`Flat.Induce.plus`](../frontier/Induce.lean#L103-L110) (private) · [statement](../frontier/Induce.lean#L103-L107) · [proof](../frontier/Induce.lean#L108-L110) | §22 |
| [`Flat.Induce.save`](../frontier/Induce.lean#L112-L117) (private) · [statement](../frontier/Induce.lean#L112-L115) · [proof](../frontier/Induce.lean#L116-L117) | §22 |
| [`Flat.Induce.copy`](../frontier/Induce.lean#L119-L124) (private) · [statement](../frontier/Induce.lean#L119-L122) · [proof](../frontier/Induce.lean#L123-L124) | §22 |
| [`Flat.Induce.storePair`](../frontier/Induce.lean#L128) | §22 |
| [`Flat.Induce.record`](../frontier/Induce.lean#L130-L177) (private) · [statement](../frontier/Induce.lean#L130-L137) · [proof](../frontier/Induce.lean#L138-L177) | [induce L43](induce.tex#L43) |
| [`Flat.Induce.Writes.mk`](../frontier/Induce.lean#L180) | §22 |
| [`Flat.Induce.Writes`](../frontier/Induce.lean#L180-L182) | §22 |
| [`Flat.Induce.Writes.casesOn`](../frontier/Induce.lean#L180-L182) | §22 |
| [`Flat.Induce.Writes.rec`](../frontier/Induce.lean#L180-L182) | §22 |
| [`Flat.Induce.Writes.recOn`](../frontier/Induce.lean#L180-L182) | §22 |
| [`Flat.Induce.Writes.held`](../frontier/Induce.lean#L181) | §22 |
| [`Flat.Induce.Writes.away`](../frontier/Induce.lean#L182) | §22 |
| [`Flat.Induce.Writes.append`](../frontier/Induce.lean#L186-L191) · [statement](../frontier/Induce.lean#L186-L187) · [proof](../frontier/Induce.lean#L188-L191) | [induce L50](induce.tex#L50) |
| [`Flat.Induce.blank`](../frontier/Induce.lean#L193) (private) · [statement](../frontier/Induce.lean#L193) · [proof](../frontier/Induce.lean#L193) | §22 |
| [`Flat.Induce.pair`](../frontier/Induce.lean#L195-L201) (private) · [statement](../frontier/Induce.lean#L195) · [proof](../frontier/Induce.lean#L196-L201) | §22 |
| [`Flat.Induce.words`](../frontier/Induce.lean#L205-L207) | §22 |
| [`Flat.Induce.length_words`](../frontier/Induce.lean#L209-L213) · [statement](../frontier/Induce.lean#L209-L210) · [proof](../frontier/Induce.lean#L211-L213) | §22 |
| [`Flat.Induce.chosen`](../frontier/Induce.lean#L215) | §22 |
| [`Flat.Induce.Marks.mk`](../frontier/Induce.lean#L217) | §22 |
| [`Flat.Induce.Marks`](../frontier/Induce.lean#L217-L219) | [induce L10](induce.tex#L10) |
| [`Flat.Induce.Marks.casesOn`](../frontier/Induce.lean#L217-L219) | §22 |
| [`Flat.Induce.Marks.rec`](../frontier/Induce.lean#L217-L219) | §22 |
| [`Flat.Induce.Marks.recOn`](../frontier/Induce.lean#L217-L219) | §22 |
| [`Flat.Induce.Marks.below`](../frontier/Induce.lean#L218) | §22 |
| [`Flat.Induce.Marks.read`](../frontier/Induce.lean#L219) | §22 |
| [`Flat.Induce.Marks.frame`](../frontier/Induce.lean#L221-L224) · [statement](../frontier/Induce.lean#L221-L222) · [proof](../frontier/Induce.lean#L223-L224) | §22 |
| [`Flat.Induce.scan`](../frontier/Induce.lean#L227-L265) (private) · [statement](../frontier/Induce.lean#L227-L232) · [proof](../frontier/Induce.lean#L233-L265) | [induce L50](induce.tex#L50) |
| [`Flat.Induce.switch`](../frontier/Induce.lean#L267-L274) (private) · [statement](../frontier/Induce.lean#L267-L268) · [proof](../frontier/Induce.lean#L269-L274) | §22 |
| [`Flat.Induce.finish`](../frontier/Induce.lean#L276-L279) (private) · [statement](../frontier/Induce.lean#L276-L277) · [proof](../frontier/Induce.lean#L278-L279) | §22 |
| [`Flat.Induce.diag`](../frontier/Induce.lean#L281) | §22 |
| [`Flat.Induce.vertices`](../frontier/Induce.lean#L283) | §22 |
| [`Flat.Induce.arcs`](../frontier/Induce.lean#L284) | §22 |
| [`Flat.Induce.pack`](../frontier/Induce.lean#L285) | [induce L10](induce.tex#L10) |
| [`Flat.Induce.length_vertices`](../frontier/Induce.lean#L287-L288) · [statement](../frontier/Induce.lean#L287-L288) · [proof](../frontier/Induce.lean#L288) | §22 |
| [`Flat.Induce.length_pack`](../frontier/Induce.lean#L290-L291) · [statement](../frontier/Induce.lean#L290-L291) · [proof](../frontier/Induce.lean#L291) | §22 |
| [`Flat.Induce.entry`](../frontier/Induce.lean#L293-L294) | [induce L10](induce.tex#L10) |
| [`Flat.Induce.childKey`](../frontier/Induce.lean#L298) | §22 |
| [`Flat.Induce.injective`](../frontier/Induce.lean#L300-L302) · [statement](../frontier/Induce.lean#L300-L301) · [proof](../frontier/Induce.lean#L302) | [induce L13](induce.tex#L13) |
| [`Flat.Induce.induced_vertices`](../frontier/Induce.lean#L305-L314) · [statement](../frontier/Induce.lean#L305-L307) · [proof](../frontier/Induce.lean#L308-L314) | [induce L55](induce.tex#L55) |
| [`Flat.Induce.induced_arcs`](../frontier/Induce.lean#L317-L327) · [statement](../frontier/Induce.lean#L317-L319) · [proof](../frontier/Induce.lean#L320-L327) | [induce L56](induce.tex#L56) |
| [`Flat.Induce.result`](../frontier/Induce.lean#L329-L330) | §22 |
| [`Flat.Induce.result_le`](../frontier/Induce.lean#L332-L340) · [statement](../frontier/Induce.lean#L332-L333) · [proof](../frontier/Induce.lean#L334-L340) | [induce L81](induce.tex#L81) |
| [`Flat.Induce.Produces.mk`](../frontier/Induce.lean#L344) | §22 |
| [`Flat.Induce.Produces`](../frontier/Induce.lean#L344-L350) | §22 |
| [`Flat.Induce.Produces.casesOn`](../frontier/Induce.lean#L344-L350) | §22 |
| [`Flat.Induce.Produces.rec`](../frontier/Induce.lean#L344-L350) | §22 |
| [`Flat.Induce.Produces.recOn`](../frontier/Induce.lean#L344-L350) | §22 |
| [`Flat.Induce.Produces.written`](../frontier/Induce.lean#L346) | §22 |
| [`Flat.Induce.Produces.trace`](../frontier/Induce.lean#L347) | §22 |
| [`Flat.Induce.produce`](../frontier/Induce.lean#L352-L386) · [statement](../frontier/Induce.lean#L352-L355) · [proof](../frontier/Induce.lean#L356-L386) | [induce L23](induce.tex#L23), [induce L33](induce.tex#L33) |
| [`Flat.Induce.Produces.halt`](../frontier/Induce.lean#L388-L396) · [statement](../frontier/Induce.lean#L388-L390) · [proof](../frontier/Induce.lean#L391-L396) | [induce L23](induce.tex#L23), [induce L33](induce.tex#L33) |
| [`Flat.Induce.indexed_time`](../frontier/Induce.lean#L399-L403) · [statement](../frontier/Induce.lean#L399-L400) · [proof](../frontier/Induce.lean#L401-L403) | [induce L23](induce.tex#L23), [induce L33](induce.tex#L33) |
| [`Flat.Induce.children`](../frontier/Induce.lean#L408-L421) · [statement](../frontier/Induce.lean#L408-L414) · [proof](../frontier/Induce.lean#L415-L421) | [induce L67](induce.tex#L67), [induce L78](induce.tex#L78) |
| [`Flat.Induce.width`](../frontier/Induce.lean#L425) | §22 |
| [`Flat.Induce.room`](../frontier/Induce.lean#L427-L431) · [statement](../frontier/Induce.lean#L427) · [proof](../frontier/Induce.lean#L428-L431) | [induce L83](induce.tex#L83) |
| [`Flat.Induce.packed_children`](../frontier/Induce.lean#L433-L444) · [statement](../frontier/Induce.lean#L433-L442) · [proof](../frontier/Induce.lean#L443-L444) | [induce L67](induce.tex#L67), [induce L78](induce.tex#L78) |
| [`Flat.Induce.bounded`](../frontier/Induce.lean#L447-L455) · [statement](../frontier/Induce.lean#L447-L450) · [proof](../frontier/Induce.lean#L451-L455) | [induce L67](induce.tex#L67), [induce L78](induce.tex#L78) |

### [Keys](../frontier/Keys.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Keys.key`](../frontier/Keys.lean#L17-L20) | [keys L3](keys.tex#L3) |
| [`Flat.Keys.left`](../frontier/Keys.lean#L22-L23) · [statement](../frontier/Keys.lean#L22-L23) · [proof](../frontier/Keys.lean#L23) | [keys L16](keys.tex#L16) |
| [`Flat.Keys.right`](../frontier/Keys.lean#L25-L26) · [statement](../frontier/Keys.lean#L25-L26) · [proof](../frontier/Keys.lean#L26) | [keys L16](keys.tex#L16) |
| [`Flat.Keys.Names.mk`](../frontier/Keys.lean#L28) | §22 |
| [`Flat.Keys.Names`](../frontier/Keys.lean#L28-L30) | §22 |
| [`Flat.Keys.Names.casesOn`](../frontier/Keys.lean#L28-L30) | §22 |
| [`Flat.Keys.Names.rec`](../frontier/Keys.lean#L28-L30) | §22 |
| [`Flat.Keys.Names.recOn`](../frontier/Keys.lean#L28-L30) | §22 |
| [`Flat.Keys.Names.inj`](../frontier/Keys.lean#L29) | §22 |
| [`Flat.Keys.Names.lt`](../frontier/Keys.lean#L30) | §22 |
| [`Flat.Keys.inherited`](../frontier/Keys.lean#L32-L36) · [statement](../frontier/Keys.lean#L32) · [proof](../frontier/Keys.lean#L33-L36) | [keys L21](keys.tex#L21), [keys L29](keys.tex#L29) |
| [`Flat.Keys.words_lt`](../frontier/Keys.lean#L38-L48) (private) · [statement](../frontier/Keys.lean#L38-L39) · [proof](../frontier/Keys.lean#L40-L48) | §22 |
| [`Flat.Keys.Records.mk`](../frontier/Keys.lean#L51) | §22 |
| [`Flat.Keys.Records`](../frontier/Keys.lean#L51-L55) | [keys L3](keys.tex#L3) |
| [`Flat.Keys.Records.casesOn`](../frontier/Keys.lean#L51-L55) | §22 |
| [`Flat.Keys.Records.rec`](../frontier/Keys.lean#L51-L55) | §22 |
| [`Flat.Keys.Records.recOn`](../frontier/Keys.lean#L51-L55) | §22 |
| [`Flat.Keys.Records.names`](../frontier/Keys.lean#L52) | §22 |
| [`Flat.Keys.Records.volume`](../frontier/Keys.lean#L53) | §22 |
| [`Flat.Keys.Records.words`](../frontier/Keys.lean#L54) | §22 |
| [`Flat.Keys.Records.length`](../frontier/Keys.lean#L55) | §22 |
| [`Flat.Keys.records`](../frontier/Keys.lean#L57-L67) · [statement](../frontier/Keys.lean#L57-L58) · [proof](../frontier/Keys.lean#L59-L67) | [keys L37](keys.tex#L37) |
| [`Flat.Keys.child_data`](../frontier/Keys.lean#L71-L74) · [statement](../frontier/Keys.lean#L71-L72) · [proof](../frontier/Keys.lean#L73-L74) | [keys L65](keys.tex#L65) |
| [`Flat.Keys.child_pack`](../frontier/Keys.lean#L76-L80) · [statement](../frontier/Keys.lean#L76-L78) · [proof](../frontier/Keys.lean#L79-L80) | §22 |
| [`Flat.Keys.child_records`](../frontier/Keys.lean#L82-L88) · [statement](../frontier/Keys.lean#L82-L86) · [proof](../frontier/Keys.lean#L87-L88) | [keys L69](keys.tex#L69) |
| [`Flat.Keys.fork_arrays`](../frontier/Keys.lean#L95-L108) · [statement](../frontier/Keys.lean#L95-L98) · [proof](../frontier/Keys.lean#L99-L108) | [keys L49](keys.tex#L49), [keys L62](keys.tex#L62) |
| [`Flat.Keys.Waiting`](../frontier/Keys.lean#L112-L116) (private) | §22 |
| [`Flat.Keys.Saved`](../frontier/Keys.lean#L118-L121) (private) | §22 |
| [`Flat.Keys.saved`](../frontier/Keys.lean#L123-L150) (private) · [statement](../frontier/Keys.lean#L123-L124) · [proof](../frontier/Keys.lean#L125-L150) | [keys L43](keys.tex#L43) |
| [`Flat.Keys.Frames`](../frontier/Keys.lean#L152-L159) | §22 |
| [`Flat.Keys.frames`](../frontier/Keys.lean#L161-L171) (private) · [statement](../frontier/Keys.lean#L161-L162) · [proof](../frontier/Keys.lean#L163-L171) | §22 |
| [`Flat.Keys.Valid`](../frontier/Keys.lean#L175-L178) | §22 |
| [`Flat.Keys.reachable`](../frontier/Keys.lean#L180-L188) · [statement](../frontier/Keys.lean#L180-L181) · [proof](../frontier/Keys.lean#L182-L188) | [keys L21](keys.tex#L21), [keys L29](keys.tex#L29) |
| [`Flat.Keys.numbered`](../frontier/Keys.lean#L190-L192) · [statement](../frontier/Keys.lean#L190-L191) · [proof](../frontier/Keys.lean#L192) | [keys L21](keys.tex#L21), [keys L29](keys.tex#L29) |
| [`Flat.Keys.current`](../frontier/Keys.lean#L194-L199) · [statement](../frontier/Keys.lean#L194-L196) · [proof](../frontier/Keys.lean#L197-L199) | §22 |
| [`Flat.Keys.width`](../frontier/Keys.lean#L203) | §22 |
| [`Flat.Keys.numbered_width`](../frontier/Keys.lean#L205-L215) · [statement](../frontier/Keys.lean#L205-L206) · [proof](../frontier/Keys.lean#L207-L215) | [keys L49](keys.tex#L49), [keys L62](keys.tex#L62) |
| [`Flat.Keys.Output`](../frontier/Keys.lean#L220-L231) | [keys L80](keys.tex#L80) |
| [`Flat.Keys.run_children`](../frontier/Keys.lean#L233-L259) · [statement](../frontier/Keys.lean#L233-L239) · [proof](../frontier/Keys.lean#L240-L259) | [keys L49](keys.tex#L49), [keys L62](keys.tex#L62) |
| [`Flat.Keys.run_numbered`](../frontier/Keys.lean#L261-L268) · [statement](../frontier/Keys.lean#L261-L267) · [proof](../frontier/Keys.lean#L268) | §22 |

### [Merge](../frontier/Merge.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Merge.program`](../frontier/Merge.lean#L19-L34) | [merge L14](merge.tex#L14) |
| [`Flat.Merge.fixed`](../frontier/Merge.lean#L36-L39) · [statement](../frontier/Merge.lean#L36) · [proof](../frontier/Merge.lean#L37-L39) | [merge L33](merge.tex#L33), [merge L42](merge.tex#L42) |
| [`Flat.Merge.Bank.mk`](../frontier/Merge.lean#L41) | §22 |
| [`Flat.Merge.Bank.mk.noConfusion`](../frontier/Merge.lean#L41) | §22 |
| [`Flat.Merge.Bank`](../frontier/Merge.lean#L41-L52) | §22 |
| [`Flat.Merge.Bank.casesOn`](../frontier/Merge.lean#L41-L52) | §22 |
| [`Flat.Merge.Bank.noConfusion`](../frontier/Merge.lean#L41-L52) | §22 |
| [`Flat.Merge.Bank.rec`](../frontier/Merge.lean#L41-L52) | §22 |
| [`Flat.Merge.Bank.recOn`](../frontier/Merge.lean#L41-L52) | §22 |
| [`Flat.Merge.Bank.mem`](../frontier/Merge.lean#L42) | §22 |
| [`Flat.Merge.Bank.R`](../frontier/Merge.lean#L43) | §22 |
| [`Flat.Merge.Bank.left`](../frontier/Merge.lean#L44) | §22 |
| [`Flat.Merge.Bank.right`](../frontier/Merge.lean#L45) | §22 |
| [`Flat.Merge.Bank.i`](../frontier/Merge.lean#L46) | §22 |
| [`Flat.Merge.Bank.e`](../frontier/Merge.lean#L47) | §22 |
| [`Flat.Merge.Bank.u`](../frontier/Merge.lean#L48) | §22 |
| [`Flat.Merge.Bank.ptr`](../frontier/Merge.lean#L49) | §22 |
| [`Flat.Merge.Bank.a`](../frontier/Merge.lean#L50) | §22 |
| [`Flat.Merge.Bank.b`](../frontier/Merge.lean#L51) | §22 |
| [`Flat.Merge.Bank.c`](../frontier/Merge.lean#L52) | §22 |
| [`Flat.Merge.Bank.data`](../frontier/Merge.lean#L54-L56) | §22 |
| [`Flat.Merge.Bank.put`](../frontier/Merge.lean#L58-L66) (private) | §22 |
| [`Flat.Merge.Bank.set`](../frontier/Merge.lean#L68-L74) (private) · [statement](../frontier/Merge.lean#L68-L70) · [proof](../frontier/Merge.lean#L71-L74) | §22 |
| [`Flat.Merge.Run`](../frontier/Merge.lean#L76-L77) | §22 |
| [`Flat.Merge.test`](../frontier/Merge.lean#L81-L85) (private) · [statement](../frontier/Merge.lean#L81-L82) · [proof](../frontier/Merge.lean#L83-L85) | §22 |
| [`Flat.Merge.skip`](../frontier/Merge.lean#L87-L91) (private) · [statement](../frontier/Merge.lean#L87-L88) · [proof](../frontier/Merge.lean#L89-L91) | §22 |
| [`Flat.Merge.load`](../frontier/Merge.lean#L93-L98) (private) · [statement](../frontier/Merge.lean#L93-L95) · [proof](../frontier/Merge.lean#L96-L98) | §22 |
| [`Flat.Merge.calcWord`](../frontier/Merge.lean#L100-L106) (private) · [statement](../frontier/Merge.lean#L100-L104) · [proof](../frontier/Merge.lean#L105-L106) | §22 |
| [`Flat.Merge.save`](../frontier/Merge.lean#L108-L113) (private) · [statement](../frontier/Merge.lean#L108-L111) · [proof](../frontier/Merge.lean#L112-L113) | §22 |
| [`Flat.Merge.Lookup.mk`](../frontier/Merge.lean#L118) | §22 |
| [`Flat.Merge.Lookup`](../frontier/Merge.lean#L118-L120) | §22 |
| [`Flat.Merge.Lookup.casesOn`](../frontier/Merge.lean#L118-L120) | §22 |
| [`Flat.Merge.Lookup.rec`](../frontier/Merge.lean#L118-L120) | §22 |
| [`Flat.Merge.Lookup.recOn`](../frontier/Merge.lean#L118-L120) | §22 |
| [`Flat.Merge.Lookup.zero`](../frontier/Merge.lean#L119) | §22 |
| [`Flat.Merge.Lookup.hit`](../frontier/Merge.lean#L120) | §22 |
| [`Flat.Merge.left`](../frontier/Merge.lean#L122-L134) (private) · [statement](../frontier/Merge.lean#L122-L124) · [proof](../frontier/Merge.lean#L125-L134) | [merge L53](merge.tex#L53) |
| [`Flat.Merge.right`](../frontier/Merge.lean#L136-L150) (private) · [statement](../frontier/Merge.lean#L136-L138) · [proof](../frontier/Merge.lean#L139-L150) | [merge L53](merge.tex#L53) |
| [`Flat.Merge.union`](../frontier/Merge.lean#L152-L153) (private) · [statement](../frontier/Merge.lean#L152-L153) · [proof](../frontier/Merge.lean#L153) | §22 |
| [`Flat.Merge.bit`](../frontier/Merge.lean#L155-L156) (private) · [statement](../frontier/Merge.lean#L155) · [proof](../frontier/Merge.lean#L156) | §22 |
| [`Flat.Merge.write`](../frontier/Merge.lean#L158-L160) | §22 |
| [`Flat.Merge.store`](../frontier/Merge.lean#L162-L177) (private) · [statement](../frontier/Merge.lean#L162-L165) · [proof](../frontier/Merge.lean#L166-L177) | [merge L61](merge.tex#L61) |
| [`Flat.Merge.record`](../frontier/Merge.lean#L179-L194) (private) · [statement](../frontier/Merge.lean#L179-L184) · [proof](../frontier/Merge.lean#L185-L194) | §22 |
| [`Flat.Merge.Cell`](../frontier/Merge.lean#L198-L199) (private) | §22 |
| [`Flat.Merge.write_away`](../frontier/Merge.lean#L201-L205) (private) · [statement](../frontier/Merge.lean#L201-L202) · [proof](../frontier/Merge.lean#L203-L205) | §22 |
| [`Flat.Merge.At`](../frontier/Merge.lean#L207-L208) (private) | §22 |
| [`Flat.Merge.write_at`](../frontier/Merge.lean#L210-L215) (private) · [statement](../frontier/Merge.lean#L210-L211) · [proof](../frontier/Merge.lean#L212-L215) | §22 |
| [`Flat.Merge.Ready.mk`](../frontier/Merge.lean#L217) (private) | §22 |
| [`Flat.Merge.Ready`](../frontier/Merge.lean#L217-L220) (private) | §22 |
| [`Flat.Merge.Ready.casesOn`](../frontier/Merge.lean#L217-L220) (private) | §22 |
| [`Flat.Merge.Ready.rec`](../frontier/Merge.lean#L217-L220) (private) | §22 |
| [`Flat.Merge.Ready.recOn`](../frontier/Merge.lean#L217-L220) (private) | §22 |
| [`Flat.Merge.Ready.l`](../frontier/Merge.lean#L218) (private) | §22 |
| [`Flat.Merge.Ready.r`](../frontier/Merge.lean#L219) (private) | §22 |
| [`Flat.Merge.Ready.s`](../frontier/Merge.lean#L220) (private) | §22 |
| [`Flat.Merge.Ready.frame`](../frontier/Merge.lean#L222-L235) (private) · [statement](../frontier/Merge.lean#L222-L223) · [proof](../frontier/Merge.lean#L224-L235) | §22 |
| [`Flat.Merge.Written.mk`](../frontier/Merge.lean#L237) (private) | §22 |
| [`Flat.Merge.Written`](../frontier/Merge.lean#L237-L240) (private) | §22 |
| [`Flat.Merge.Written.casesOn`](../frontier/Merge.lean#L237-L240) (private) | §22 |
| [`Flat.Merge.Written.rec`](../frontier/Merge.lean#L237-L240) (private) | §22 |
| [`Flat.Merge.Written.recOn`](../frontier/Merge.lean#L237-L240) (private) | §22 |
| [`Flat.Merge.Written.values`](../frontier/Merge.lean#L239) (private) | §22 |
| [`Flat.Merge.Written.frame`](../frontier/Merge.lean#L240) (private) | §22 |
| [`Flat.Merge.Written.cons`](../frontier/Merge.lean#L242-L264) (private) · [statement](../frontier/Merge.lean#L242-L245) · [proof](../frontier/Merge.lean#L246-L264) | §22 |
| [`Flat.Merge.scan`](../frontier/Merge.lean#L266-L293) (private) · [statement](../frontier/Merge.lean#L266-L271) · [proof](../frontier/Merge.lean#L272-L293) | [merge L67](merge.tex#L67) |
| [`Flat.Merge.entry`](../frontier/Merge.lean#L295-L296) | [merge L14](merge.tex#L14) |
| [`Flat.Merge.rejected`](../frontier/Merge.lean#L299-L316) · [statement](../frontier/Merge.lean#L299-L303) · [proof](../frontier/Merge.lean#L304-L316) | [merge L33](merge.tex#L33), [merge L42](merge.tex#L42) |
| [`Flat.Merge.W`](../frontier/Merge.lean#L320-L323) | [merge L14](merge.tex#L14) |
| [`Flat.Merge.charge`](../frontier/Merge.lean#L325-L332) | §22 |
| [`Flat.Merge.join_eq`](../frontier/Merge.lean#L334-L343) · [statement](../frontier/Merge.lean#L334-L340) · [proof](../frontier/Merge.lean#L341-L343) | [merge L72](merge.tex#L72), [merge L83](merge.tex#L83), [schedule L63](schedule.tex#L63) |
| [`Flat.Merge.charge_le`](../frontier/Merge.lean#L345-L358) · [statement](../frontier/Merge.lean#L345-L350) · [proof](../frontier/Merge.lean#L351-L358) | [merge L72](merge.tex#L72), [merge L83](merge.tex#L83) |
| [`Flat.Merge.lookup`](../frontier/Merge.lean#L360-L371) (private) · [statement](../frontier/Merge.lean#L360-L364) · [proof](../frontier/Merge.lean#L365-L371) | [merge L56](merge.tex#L56) |
| [`Flat.Merge.Merged.mk`](../frontier/Merge.lean#L374) | §22 |
| [`Flat.Merge.Merged`](../frontier/Merge.lean#L374-L385) | §22 |
| [`Flat.Merge.Merged.casesOn`](../frontier/Merge.lean#L374-L385) | §22 |
| [`Flat.Merge.Merged.rec`](../frontier/Merge.lean#L374-L385) | §22 |
| [`Flat.Merge.Merged.recOn`](../frontier/Merge.lean#L374-L385) | §22 |
| [`Flat.Merge.Merged.left`](../frontier/Merge.lean#L377) | §22 |
| [`Flat.Merge.Merged.right`](../frontier/Merge.lean#L378) | §22 |
| [`Flat.Merge.Merged.union`](../frontier/Merge.lean#L379) | §22 |
| [`Flat.Merge.Merged.frame`](../frontier/Merge.lean#L380) | §22 |
| [`Flat.Merge.Merged.untouched`](../frontier/Merge.lean#L381) | §22 |
| [`Flat.Merge.Merged.trace`](../frontier/Merge.lean#L382) | §22 |
| [`Flat.Merge.Merged.halt`](../frontier/Merge.lean#L384) | §22 |
| [`Flat.Merge.merge`](../frontier/Merge.lean#L387-L428) · [statement](../frontier/Merge.lean#L387-L396) · [proof](../frontier/Merge.lean#L397-L428) | [merge L33](merge.tex#L33), [merge L42](merge.tex#L42) |
| [`Flat.Merge.failure`](../frontier/Merge.lean#L430-L445) · [statement](../frontier/Merge.lean#L430-L438) · [proof](../frontier/Merge.lean#L439-L445) | [merge L72](merge.tex#L72), [merge L83](merge.tex#L83) |
| [`Flat.Merge.width`](../frontier/Merge.lean#L449) | §22 |
| [`Flat.Merge.room`](../frontier/Merge.lean#L451-L454) · [statement](../frontier/Merge.lean#L451) · [proof](../frontier/Merge.lean#L452-L454) | [merge L94](merge.tex#L94) |
| [`Flat.Merge.bounded`](../frontier/Merge.lean#L457-L467) · [statement](../frontier/Merge.lean#L457-L461) · [proof](../frontier/Merge.lean#L462-L467) | [merge L97](merge.tex#L97) |

### [Store](../frontier/Store.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Store.bits`](../frontier/Store.lean#L20-L21) | §22 |
| [`Flat.Store.at_key`](../frontier/Store.lean#L23-L29) · [statement](../frontier/Store.lean#L23-L24) · [proof](../frontier/Store.lean#L25-L29) | [ports L38](ports.tex#L38) |
| [`Flat.Store.image`](../frontier/Store.lean#L31-L36) | §22 |
| [`Flat.Store.Parent.mk`](../frontier/Store.lean#L38) | §22 |
| [`Flat.Store.Parent`](../frontier/Store.lean#L38-L43) | [ports L9](ports.tex#L9) |
| [`Flat.Store.Parent.casesOn`](../frontier/Store.lean#L38-L43) | §22 |
| [`Flat.Store.Parent.rec`](../frontier/Store.lean#L38-L43) | §22 |
| [`Flat.Store.Parent.recOn`](../frontier/Store.lean#L38-L43) | §22 |
| [`Flat.Store.Parent.a`](../frontier/Store.lean#L40) | §22 |
| [`Flat.Store.Parent.b`](../frontier/Store.lean#L41) | §22 |
| [`Flat.Store.Parent.s`](../frontier/Store.lean#L42) | §22 |
| [`Flat.Store.Parent.graph`](../frontier/Store.lean#L43) | §22 |
| [`Flat.Store.realizes`](../frontier/Store.lean#L45-L61) · [statement](../frontier/Store.lean#L45-L46) · [proof](../frontier/Store.lean#L47-L61) | [ports L38](ports.tex#L38) |
| [`Flat.Store.small_words`](../frontier/Store.lean#L63-L72) (private) · [statement](../frontier/Store.lean#L63-L64) · [proof](../frontier/Store.lean#L65-L72) | §22 |
| [`Flat.Store.image_fits`](../frontier/Store.lean#L74-L92) · [statement](../frontier/Store.lean#L74-L75) · [proof](../frontier/Store.lean#L76-L92) | [ports L39](ports.tex#L39) |
| [`Flat.Store.width`](../frontier/Store.lean#L95) | §22 |
| [`Flat.Store.capacity`](../frontier/Store.lean#L97-L102) · [statement](../frontier/Store.lean#L97-L98) · [proof](../frontier/Store.lean#L99-L102) | [ports L33](ports.tex#L33) |
| [`Flat.Store.Parent.frame`](../frontier/Store.lean#L105-L111) · [statement](../frontier/Store.lean#L105-L107) · [proof](../frontier/Store.lean#L108-L111) | [ports L48](ports.tex#L48) |
| [`Flat.Store.fork`](../frontier/Store.lean#L115-L124) · [statement](../frontier/Store.lean#L115-L122) · [proof](../frontier/Store.lean#L123-L124) | [ports L43](ports.tex#L43) |

### [Ports](../frontier/Ports.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Ports.Replies.mk`](../frontier/Ports.lean#L26) | §22 |
| [`Flat.Ports.Replies`](../frontier/Ports.lean#L26-L31) | [ports L9](ports.tex#L9) |
| [`Flat.Ports.Replies.casesOn`](../frontier/Ports.lean#L26-L31) | §22 |
| [`Flat.Ports.Replies.rec`](../frontier/Ports.lean#L26-L31) | §22 |
| [`Flat.Ports.Replies.recOn`](../frontier/Ports.lean#L26-L31) | §22 |
| [`Flat.Ports.Replies.parent`](../frontier/Ports.lean#L29) | §22 |
| [`Flat.Ports.Replies.left`](../frontier/Ports.lean#L30) | §22 |
| [`Flat.Ports.Replies.right`](../frontier/Ports.lean#L31) | §22 |
| [`Flat.Ports.replies_exist`](../frontier/Ports.lean#L34-L56) · [statement](../frontier/Ports.lean#L34-L37) · [proof](../frontier/Ports.lean#L38-L56) | [ports L46](ports.tex#L46) |
| [`Flat.Ports.together`](../frontier/Ports.lean#L58-L75) · [statement](../frontier/Ports.lean#L58-L66) · [proof](../frontier/Ports.lean#L67-L75) | [ports L19](ports.tex#L19), [ports L30](ports.tex#L30) |
| [`Flat.Ports.Local`](../frontier/Ports.lean#L77-L87) | §22 |
| [`Flat.Ports.local_spec`](../frontier/Ports.lean#L89-L100) · [statement](../frontier/Ports.lean#L89-L90) · [proof](../frontier/Ports.lean#L91-L100) | [ports L30](ports.tex#L30) |
| [`Flat.Ports.all_entries`](../frontier/Ports.lean#L105-L113) · [statement](../frontier/Ports.lean#L105-L108) · [proof](../frontier/Ports.lean#L109-L113) | [ports L19](ports.tex#L19), [ports L30](ports.tex#L30) |
| [`Flat.Ports.splitPrice`](../frontier/Ports.lean#L116-L121) | [ports L55](ports.tex#L55) |
| [`Flat.Ports.split_le`](../frontier/Ports.lean#L123-L139) · [statement](../frontier/Ports.lean#L123) · [proof](../frontier/Ports.lean#L124-L139) | [ports L99](ports.tex#L99) |
| [`Flat.Ports.joinPrice`](../frontier/Ports.lean#L141-L144) | [ports L55](ports.tex#L55) |
| [`Flat.Ports.join_le`](../frontier/Ports.lean#L146-L150) · [statement](../frontier/Ports.lean#L146-L147) · [proof](../frontier/Ports.lean#L148-L150) | [ports L101](ports.tex#L101) |
| [`Flat.Ports.returning`](../frontier/Ports.lean#L152-L155) | §22 |
| [`Flat.Ports.price`](../frontier/Ports.lean#L157-L160) | §22 |
| [`Flat.Ports.price_le`](../frontier/Ports.lean#L162-L169) · [statement](../frontier/Ports.lean#L162) · [proof](../frontier/Ports.lean#L163-L169) | §22 |
| [`Flat.Ports.bill_le`](../frontier/Ports.lean#L171-L176) · [statement](../frontier/Ports.lean#L171) · [proof](../frontier/Ports.lean#L172-L176) | [ports L103](ports.tex#L103) |
| [`Flat.Ports.total`](../frontier/Ports.lean#L180-L181) | [ports L55](ports.tex#L55) |
| [`Flat.Ports.total_le`](../frontier/Ports.lean#L183-L188) · [statement](../frontier/Ports.lean#L183) · [proof](../frontier/Ports.lean#L184-L188) | [ports L94](ports.tex#L94) |
| [`Flat.Ports.root_bound`](../frontier/Ports.lean#L190-L195) · [statement](../frontier/Ports.lean#L190-L191) · [proof](../frontier/Ports.lean#L192-L195) | [ports L85](ports.tex#L85), [ports L94](ports.tex#L94) |
| [`Flat.Ports.clipped`](../frontier/Ports.lean#L197-L205) · [statement](../frontier/Ports.lean#L197-L202) · [proof](../frontier/Ports.lean#L203-L205) | [ports L85](ports.tex#L85), [ports L94](ports.tex#L94) |

## [23. Data storage throughout the recursion](slots.tex)

### [Copy](../frontier/Copy.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Copy.program`](../frontier/Copy.lean#L17-L24) | [copy L3](copy.tex#L3) |
| [`Flat.Copy.fixed`](../frontier/Copy.lean#L26-L29) · [statement](../frontier/Copy.lean#L26) · [proof](../frontier/Copy.lean#L27-L29) | [copy L26](copy.tex#L26) |
| [`Flat.Copy.Bank.mk`](../frontier/Copy.lean#L31) | §23 |
| [`Flat.Copy.Bank.mk.noConfusion`](../frontier/Copy.lean#L31) | §23 |
| [`Flat.Copy.Bank`](../frontier/Copy.lean#L31-L36) | §23 |
| [`Flat.Copy.Bank.casesOn`](../frontier/Copy.lean#L31-L36) | §23 |
| [`Flat.Copy.Bank.noConfusion`](../frontier/Copy.lean#L31-L36) | §23 |
| [`Flat.Copy.Bank.rec`](../frontier/Copy.lean#L31-L36) | §23 |
| [`Flat.Copy.Bank.recOn`](../frontier/Copy.lean#L31-L36) | §23 |
| [`Flat.Copy.Bank.mem`](../frontier/Copy.lean#L32) | §23 |
| [`Flat.Copy.Bank.i`](../frontier/Copy.lean#L33) | §23 |
| [`Flat.Copy.Bank.e`](../frontier/Copy.lean#L34) | §23 |
| [`Flat.Copy.Bank.j`](../frontier/Copy.lean#L35) | §23 |
| [`Flat.Copy.Bank.x`](../frontier/Copy.lean#L36) | §23 |
| [`Flat.Copy.Bank.data`](../frontier/Copy.lean#L38) | §23 |
| [`Flat.Copy.entry`](../frontier/Copy.lean#L40) | [copy L3](copy.tex#L3) |
| [`Flat.Copy.Bank.set_i`](../frontier/Copy.lean#L42-L46) (private) · [statement](../frontier/Copy.lean#L42-L43) · [proof](../frontier/Copy.lean#L44-L46) | §23 |
| [`Flat.Copy.Bank.set_j`](../frontier/Copy.lean#L48-L52) (private) · [statement](../frontier/Copy.lean#L48-L49) · [proof](../frontier/Copy.lean#L50-L52) | §23 |
| [`Flat.Copy.Bank.set_x`](../frontier/Copy.lean#L54-L58) (private) · [statement](../frontier/Copy.lean#L54-L55) · [proof](../frontier/Copy.lean#L56-L58) | §23 |
| [`Flat.Copy.Run`](../frontier/Copy.lean#L60-L61) | §23 |
| [`Flat.Copy.stop`](../frontier/Copy.lean#L65-L68) (private) · [statement](../frontier/Copy.lean#L65) · [proof](../frontier/Copy.lean#L66-L68) | §23 |
| [`Flat.Copy.iteration`](../frontier/Copy.lean#L70-L99) (private) · [statement](../frontier/Copy.lean#L70-L72) · [proof](../frontier/Copy.lean#L73-L99) | [copy L32](copy.tex#L32) |
| [`Flat.Copy.single`](../frontier/Copy.lean#L101-L107) (private) · [statement](../frontier/Copy.lean#L101) · [proof](../frontier/Copy.lean#L102-L107) | §23 |
| [`Flat.Copy.loop`](../frontier/Copy.lean#L111-L134) (private) · [statement](../frontier/Copy.lean#L111-L116) · [proof](../frontier/Copy.lean#L117-L134) | §23 |
| [`Flat.Copy.Copied.mk`](../frontier/Copy.lean#L136) | §23 |
| [`Flat.Copy.Copied`](../frontier/Copy.lean#L136-L141) | §23 |
| [`Flat.Copy.Copied.casesOn`](../frontier/Copy.lean#L136-L141) | §23 |
| [`Flat.Copy.Copied.rec`](../frontier/Copy.lean#L136-L141) | §23 |
| [`Flat.Copy.Copied.recOn`](../frontier/Copy.lean#L136-L141) | §23 |
| [`Flat.Copy.Copied.written`](../frontier/Copy.lean#L137) | §23 |
| [`Flat.Copy.Copied.source`](../frontier/Copy.lean#L138) | §23 |
| [`Flat.Copy.Copied.input`](../frontier/Copy.lean#L139) | §23 |
| [`Flat.Copy.Copied.trace`](../frontier/Copy.lean#L140) | §23 |
| [`Flat.Copy.copy`](../frontier/Copy.lean#L143-L148) · [statement](../frontier/Copy.lean#L143-L146) · [proof](../frontier/Copy.lean#L147-L148) | [copy L11](copy.tex#L11), [copy L25](copy.tex#L25) |
| [`Flat.Copy.Copied.halt`](../frontier/Copy.lean#L150-L157) · [statement](../frontier/Copy.lean#L150-L152) · [proof](../frontier/Copy.lean#L153-L157) | [copy L11](copy.tex#L11), [copy L25](copy.tex#L25) |
| [`Flat.Copy.Copied.get`](../frontier/Copy.lean#L159-L160) · [statement](../frontier/Copy.lean#L159-L160) · [proof](../frontier/Copy.lean#L160) | §23 |
| [`Flat.Copy.Copied.fits`](../frontier/Copy.lean#L162-L171) · [statement](../frontier/Copy.lean#L162-L163) · [proof](../frontier/Copy.lean#L164-L171) | [copy L47](copy.tex#L47) |
| [`Flat.Copy.bounded`](../frontier/Copy.lean#L173-L182) · [statement](../frontier/Copy.lean#L173-L176) · [proof](../frontier/Copy.lean#L177-L182) | [copy L11](copy.tex#L11), [copy L25](copy.tex#L25) |

### [Scatter](../frontier/Scatter.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Scatter.program`](../frontier/Scatter.lean#L19-L24) | [scatter L8](scatter.tex#L8) |
| [`Flat.Scatter.fixed`](../frontier/Scatter.lean#L26-L29) · [statement](../frontier/Scatter.lean#L26) · [proof](../frontier/Scatter.lean#L27-L29) | [scatter L17](scatter.tex#L17), [scatter L31](scatter.tex#L31) |
| [`Flat.Scatter.bank`](../frontier/Scatter.lean#L31) | §23 |
| [`Flat.Scatter.entry`](../frontier/Scatter.lean#L36-L37) | [scatter L8](scatter.tex#L8) |
| [`Flat.Scatter.op`](../frontier/Scatter.lean#L39-L42) (private) · [statement](../frontier/Scatter.lean#L39-L41) · [proof](../frontier/Scatter.lean#L42) | §23 |
| [`Flat.Scatter.advance`](../frontier/Scatter.lean#L44-L54) (private) · [statement](../frontier/Scatter.lean#L44-L47) · [proof](../frontier/Scatter.lean#L48-L54) | §23 |
| [`Flat.Scatter.record`](../frontier/Scatter.lean#L57-L97) (private) · [statement](../frontier/Scatter.lean#L57-L60) · [proof](../frontier/Scatter.lean#L61-L97) | [scatter L37](scatter.tex#L37) |
| [`Flat.Scatter.scan`](../frontier/Scatter.lean#L101-L147) (private) · [statement](../frontier/Scatter.lean#L101-L109) · [proof](../frontier/Scatter.lean#L110-L147) | [scatter L45](scatter.tex#L45) |
| [`Flat.Scatter.Copied.mk`](../frontier/Scatter.lean#L151) | §23 |
| [`Flat.Scatter.Copied`](../frontier/Scatter.lean#L151-L158) | §23 |
| [`Flat.Scatter.Copied.casesOn`](../frontier/Scatter.lean#L151-L158) | §23 |
| [`Flat.Scatter.Copied.rec`](../frontier/Scatter.lean#L151-L158) | §23 |
| [`Flat.Scatter.Copied.recOn`](../frontier/Scatter.lean#L151-L158) | §23 |
| [`Flat.Scatter.Copied.written`](../frontier/Scatter.lean#L153) | §23 |
| [`Flat.Scatter.Copied.frame`](../frontier/Scatter.lean#L154) | §23 |
| [`Flat.Scatter.Copied.untouched`](../frontier/Scatter.lean#L155) | §23 |
| [`Flat.Scatter.Copied.trace`](../frontier/Scatter.lean#L156) | §23 |
| [`Flat.Scatter.Copied.halt`](../frontier/Scatter.lean#L158) | §23 |
| [`Flat.Scatter.copy`](../frontier/Scatter.lean#L160-L175) · [statement](../frontier/Scatter.lean#L160-L165) · [proof](../frontier/Scatter.lean#L166-L175) | [scatter L17](scatter.tex#L17), [scatter L31](scatter.tex#L31) |
| [`Flat.Scatter.Copied.fits`](../frontier/Scatter.lean#L177-L185) · [statement](../frontier/Scatter.lean#L177-L178) · [proof](../frontier/Scatter.lean#L179-L185) | [scatter L50](scatter.tex#L50) |
| [`Flat.Scatter.bounded`](../frontier/Scatter.lean#L187-L197) · [statement](../frontier/Scatter.lean#L187-L190) · [proof](../frontier/Scatter.lean#L191-L197) | [scatter L17](scatter.tex#L17), [scatter L31](scatter.tex#L31) |

### [SplitStart](../frontier/SplitStart.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SplitStart.program`](../frontier/SplitStart.lean#L23-L35) | [splitstart L12](splitstart.tex#L12) |
| [`Flat.SplitStart.fixed`](../frontier/SplitStart.lean#L37-L40) · [statement](../frontier/SplitStart.lean#L37) · [proof](../frontier/SplitStart.lean#L38-L40) | §23 |
| [`Flat.SplitStart.ram`](../frontier/SplitStart.lean#L45-L48) | §23 |
| [`Flat.SplitStart.status`](../frontier/SplitStart.lean#L50-L53) | §23 |
| [`Flat.SplitStart.masks`](../frontier/SplitStart.lean#L55-L56) | §23 |
| [`Flat.SplitStart.answer`](../frontier/SplitStart.lean#L62-L66) | §23 |
| [`Flat.SplitStart.residual`](../frontier/SplitStart.lean#L68-L73) | §23 |
| [`Flat.SplitStart.charge`](../frontier/SplitStart.lean#L75-L76) | §23 |
| [`Flat.SplitStart.agreement`](../frontier/SplitStart.lean#L78-L82) · [statement](../frontier/SplitStart.lean#L78) · [proof](../frontier/SplitStart.lean#L79-L82) | [rounds L62](rounds.tex#L62), [splitstart L78](splitstart.tex#L78), [splitstart L87](splitstart.tex#L87) |
| [`Flat.SplitStart.indexed_time`](../frontier/SplitStart.lean#L84-L94) · [statement](../frontier/SplitStart.lean#L84-L86) · [proof](../frontier/SplitStart.lean#L87-L94) | [rounds L71](rounds.tex#L71), [splitpivot L59](splitpivot.tex#L59), [splitstart L87](splitstart.tex#L87) |
| [`Flat.SplitStart.charge_le`](../frontier/SplitStart.lean#L96-L100) · [statement](../frontier/SplitStart.lean#L96) · [proof](../frontier/SplitStart.lean#L97-L100) | [splitstart L78](splitstart.tex#L78), [splitstart L87](splitstart.tex#L87) |
| [`Flat.SplitStart.Bank.mk`](../frontier/SplitStart.lean#L104) | §23 |
| [`Flat.SplitStart.Bank.mk.noConfusion`](../frontier/SplitStart.lean#L104) | §23 |
| [`Flat.SplitStart.Bank`](../frontier/SplitStart.lean#L104-L114) | §23 |
| [`Flat.SplitStart.Bank.casesOn`](../frontier/SplitStart.lean#L104-L114) | §23 |
| [`Flat.SplitStart.Bank.noConfusion`](../frontier/SplitStart.lean#L104-L114) | §23 |
| [`Flat.SplitStart.Bank.rec`](../frontier/SplitStart.lean#L104-L114) | §23 |
| [`Flat.SplitStart.Bank.recOn`](../frontier/SplitStart.lean#L104-L114) | §23 |
| [`Flat.SplitStart.Bank.mem`](../frontier/SplitStart.lean#L105) | §23 |
| [`Flat.SplitStart.Bank.i`](../frontier/SplitStart.lean#L106) | §23 |
| [`Flat.SplitStart.Bank.stop`](../frontier/SplitStart.lean#L107) | §23 |
| [`Flat.SplitStart.Bank.R`](../frontier/SplitStart.lean#L108) | §23 |
| [`Flat.SplitStart.Bank.k`](../frontier/SplitStart.lean#L109) | §23 |
| [`Flat.SplitStart.Bank.flag`](../frontier/SplitStart.lean#L110) | §23 |
| [`Flat.SplitStart.Bank.pivot`](../frontier/SplitStart.lean#L111) | §23 |
| [`Flat.SplitStart.Bank.x`](../frontier/SplitStart.lean#L112) | §23 |
| [`Flat.SplitStart.Bank.y`](../frontier/SplitStart.lean#L113) | §23 |
| [`Flat.SplitStart.Bank.count`](../frontier/SplitStart.lean#L114) | §23 |
| [`Flat.SplitStart.Bank.data`](../frontier/SplitStart.lean#L116-L117) | §23 |
| [`Flat.SplitStart.entry`](../frontier/SplitStart.lean#L119-L120) | §23 |
| [`Flat.SplitStart.reply`](../frontier/SplitStart.lean#L122-L123) | [pivotreply L15](pivotreply.tex#L15), [splitstart L12](splitstart.tex#L12) |
| [`Flat.SplitStart.Run`](../frontier/SplitStart.lean#L125-L126) | §23 |
| [`Flat.SplitStart.Ready`](../frontier/SplitStart.lean#L131-L136) | §23 |
| [`Flat.SplitStart.Produces.mk`](../frontier/SplitStart.lean#L140) | §23 |
| [`Flat.SplitStart.Produces`](../frontier/SplitStart.lean#L140-L151) | §23 |
| [`Flat.SplitStart.Produces.casesOn`](../frontier/SplitStart.lean#L140-L151) | §23 |
| [`Flat.SplitStart.Produces.rec`](../frontier/SplitStart.lean#L140-L151) | §23 |
| [`Flat.SplitStart.Produces.recOn`](../frontier/SplitStart.lean#L140-L151) | §23 |
| [`Flat.SplitStart.Produces.path`](../frontier/SplitStart.lean#L142) | §23 |
| [`Flat.SplitStart.Produces.ready`](../frontier/SplitStart.lean#L149) | §23 |
| [`Flat.SplitStart.Produces.frame`](../frontier/SplitStart.lean#L150) | §23 |
| [`Flat.SplitStart.Produces.graph`](../frontier/SplitStart.lean#L151) | §23 |
| [`Flat.SplitStart.Bank.put`](../frontier/SplitStart.lean#L154-L162) (private) | §23 |
| [`Flat.SplitStart.Bank.set`](../frontier/SplitStart.lean#L164-L169) (private) · [statement](../frontier/SplitStart.lean#L164-L165) · [proof](../frontier/SplitStart.lean#L166-L169) | §23 |
| [`Flat.SplitStart.jump`](../frontier/SplitStart.lean#L171-L173) (private) · [statement](../frontier/SplitStart.lean#L171-L172) · [proof](../frontier/SplitStart.lean#L173) | §23 |
| [`Flat.SplitStart.yes`](../frontier/SplitStart.lean#L175-L179) (private) · [statement](../frontier/SplitStart.lean#L175-L176) · [proof](../frontier/SplitStart.lean#L177-L179) | §23 |
| [`Flat.SplitStart.no`](../frontier/SplitStart.lean#L181-L185) (private) · [statement](../frontier/SplitStart.lean#L181-L182) · [proof](../frontier/SplitStart.lean#L183-L185) | §23 |
| [`Flat.SplitStart.fetch`](../frontier/SplitStart.lean#L187-L192) (private) · [statement](../frontier/SplitStart.lean#L187-L189) · [proof](../frontier/SplitStart.lean#L190-L192) | §23 |
| [`Flat.SplitStart.save`](../frontier/SplitStart.lean#L194-L198) (private) · [statement](../frontier/SplitStart.lean#L194-L196) · [proof](../frontier/SplitStart.lean#L197-L198) | §23 |
| [`Flat.SplitStart.add`](../frontier/SplitStart.lean#L200-L206) (private) · [statement](../frontier/SplitStart.lean#L200-L203) · [proof](../frontier/SplitStart.lean#L204-L206) | §23 |
| [`Flat.SplitStart.rewind`](../frontier/SplitStart.lean#L208-L212) (private) · [statement](../frontier/SplitStart.lean#L208-L209) · [proof](../frontier/SplitStart.lean#L210-L212) | §23 |
| [`Flat.SplitStart.atPC`](../frontier/SplitStart.lean#L214) (private) | §23 |
| [`Flat.SplitStart.stride`](../frontier/SplitStart.lean#L215) (private) | §23 |
| [`Flat.SplitStart.write`](../frontier/SplitStart.lean#L217-L218) (private) | §23 |
| [`Flat.SplitStart.record`](../frontier/SplitStart.lean#L222-L245) (private) · [statement](../frontier/SplitStart.lean#L222-L225) · [proof](../frontier/SplitStart.lean#L226-L245) | §23 |
| [`Flat.SplitStart.touches`](../frontier/SplitStart.lean#L248-L249) (private) | §23 |
| [`Flat.SplitStart.values`](../frontier/SplitStart.lean#L251-L252) (private) | §23 |
| [`Flat.SplitStart.Painted.mk`](../frontier/SplitStart.lean#L254) (private) | §23 |
| [`Flat.SplitStart.Painted`](../frontier/SplitStart.lean#L254-L257) (private) | §23 |
| [`Flat.SplitStart.Painted.casesOn`](../frontier/SplitStart.lean#L254-L257) (private) | §23 |
| [`Flat.SplitStart.Painted.rec`](../frontier/SplitStart.lean#L254-L257) (private) | §23 |
| [`Flat.SplitStart.Painted.recOn`](../frontier/SplitStart.lean#L254-L257) (private) | §23 |
| [`Flat.SplitStart.Painted.here`](../frontier/SplitStart.lean#L256) (private) | §23 |
| [`Flat.SplitStart.Painted.elsewhere`](../frontier/SplitStart.lean#L257) (private) | §23 |
| [`Flat.SplitStart.Painted.cons`](../frontier/SplitStart.lean#L261-L289) (private) · [statement](../frontier/SplitStart.lean#L261-L263) · [proof](../frontier/SplitStart.lean#L264-L289) | §23 |
| [`Flat.SplitStart.Painted.frame`](../frontier/SplitStart.lean#L291-L296) (private) · [statement](../frontier/SplitStart.lean#L291-L292) · [proof](../frontier/SplitStart.lean#L293-L296) | §23 |
| [`Flat.SplitStart.scan`](../frontier/SplitStart.lean#L298-L326) (private) · [statement](../frontier/SplitStart.lean#L298-L304) · [proof](../frontier/SplitStart.lean#L305-L326) | [splitstart L43](splitstart.tex#L43) |
| [`Flat.SplitStart.zero_marks`](../frontier/SplitStart.lean#L328-L330) (private) · [statement](../frontier/SplitStart.lean#L328-L329) · [proof](../frontier/SplitStart.lean#L330) | §23 |
| [`Flat.SplitStart.keep_zero`](../frontier/SplitStart.lean#L332-L340) (private) · [statement](../frontier/SplitStart.lean#L332-L333) · [proof](../frontier/SplitStart.lean#L334-L340) | §23 |
| [`Flat.SplitStart.second_pass`](../frontier/SplitStart.lean#L343-L363) (private) · [statement](../frontier/SplitStart.lean#L343-L348) · [proof](../frontier/SplitStart.lean#L349-L363) | §23 |
| [`Flat.SplitStart.patch`](../frontier/SplitStart.lean#L365) | §23 |
| [`Flat.SplitStart.patch_run`](../frontier/SplitStart.lean#L367-L376) (private) · [statement](../frontier/SplitStart.lean#L367-L368) · [proof](../frontier/SplitStart.lean#L369-L376) | §23 |
| [`Flat.SplitStart.patch_parent`](../frontier/SplitStart.lean#L378-L411) (private) · [statement](../frontier/SplitStart.lean#L378-L382) · [proof](../frontier/SplitStart.lean#L383-L411) | [splitstart L67](splitstart.tex#L67) |
| [`Flat.SplitStart.finish`](../frontier/SplitStart.lean#L416-L460) · [statement](../frontier/SplitStart.lean#L416-L423) · [proof](../frontier/SplitStart.lean#L424-L460) | [splitpivot L34](splitpivot.tex#L34) |
| [`Flat.SplitStart.prefixRun`](../frontier/SplitStart.lean#L465-L490) · [statement](../frontier/SplitStart.lean#L465-L471) · [proof](../frontier/SplitStart.lean#L472-L490) | [splitpivot L22](splitpivot.tex#L22) |
| [`Flat.SplitStart.setup_at`](../frontier/SplitStart.lean#L492-L503) · [statement](../frontier/SplitStart.lean#L492-L495) · [proof](../frontier/SplitStart.lean#L496-L503) | [splitstart L21](splitstart.tex#L21), [splitstart L43](splitstart.tex#L43) |
| [`Flat.SplitStart.setup`](../frontier/SplitStart.lean#L505-L509) · [statement](../frontier/SplitStart.lean#L505-L508) · [proof](../frontier/SplitStart.lean#L509) | §23 |
| [`Flat.SplitStart.entry_bounded`](../frontier/SplitStart.lean#L513-L530) · [statement](../frontier/SplitStart.lean#L513-L515) · [proof](../frontier/SplitStart.lean#L516-L530) | [splitstart L73](splitstart.tex#L73) |
| [`Flat.SplitStart.reply_bounded`](../frontier/SplitStart.lean#L533-L547) · [statement](../frontier/SplitStart.lean#L533-L534) · [proof](../frontier/SplitStart.lean#L535-L547) | [splitstart L73](splitstart.tex#L73) |
| [`Flat.SplitStart.Produces.bounded`](../frontier/SplitStart.lean#L549-L555) · [statement](../frontier/SplitStart.lean#L549-L551) · [proof](../frontier/SplitStart.lean#L552-L555) | [splitstart L21](splitstart.tex#L21), [splitstart L43](splitstart.tex#L43) |

### [Reinsert](../frontier/Reinsert.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Reinsert.program`](../frontier/Reinsert.lean#L21-L32) | [reinsert L3](reinsert.tex#L3) |
| [`Flat.Reinsert.fixed`](../frontier/Reinsert.lean#L34-L37) · [statement](../frontier/Reinsert.lean#L34) · [proof](../frontier/Reinsert.lean#L35-L37) | [reinsert L11](reinsert.tex#L11) |
| [`Flat.Reinsert.Bank.mk`](../frontier/Reinsert.lean#L39) | §23 |
| [`Flat.Reinsert.Bank.mk.noConfusion`](../frontier/Reinsert.lean#L39) | §23 |
| [`Flat.Reinsert.Bank`](../frontier/Reinsert.lean#L39-L51) | §23 |
| [`Flat.Reinsert.Bank.casesOn`](../frontier/Reinsert.lean#L39-L51) | §23 |
| [`Flat.Reinsert.Bank.noConfusion`](../frontier/Reinsert.lean#L39-L51) | §23 |
| [`Flat.Reinsert.Bank.rec`](../frontier/Reinsert.lean#L39-L51) | §23 |
| [`Flat.Reinsert.Bank.recOn`](../frontier/Reinsert.lean#L39-L51) | §23 |
| [`Flat.Reinsert.Bank.mem`](../frontier/Reinsert.lean#L40) | §23 |
| [`Flat.Reinsert.Bank.i`](../frontier/Reinsert.lean#L41) | §23 |
| [`Flat.Reinsert.Bank.e`](../frontier/Reinsert.lean#L42) | §23 |
| [`Flat.Reinsert.Bank.h`](../frontier/Reinsert.lean#L43) | §23 |
| [`Flat.Reinsert.Bank.g`](../frontier/Reinsert.lean#L44) | §23 |
| [`Flat.Reinsert.Bank.j`](../frontier/Reinsert.lean#L45) | §23 |
| [`Flat.Reinsert.Bank.pivot`](../frontier/Reinsert.lean#L46) | §23 |
| [`Flat.Reinsert.Bank.count`](../frontier/Reinsert.lean#L47) | §23 |
| [`Flat.Reinsert.Bank.u`](../frontier/Reinsert.lean#L48) | §23 |
| [`Flat.Reinsert.Bank.ptr`](../frontier/Reinsert.lean#L49) | §23 |
| [`Flat.Reinsert.Bank.bit`](../frontier/Reinsert.lean#L50) | §23 |
| [`Flat.Reinsert.Bank.mode`](../frontier/Reinsert.lean#L51) | §23 |
| [`Flat.Reinsert.Bank.data`](../frontier/Reinsert.lean#L53-L54) | §23 |
| [`Flat.Reinsert.Bank.put`](../frontier/Reinsert.lean#L56-L64) (private) | §23 |
| [`Flat.Reinsert.writable`](../frontier/Reinsert.lean#L66-L67) (private) | §23 |
| [`Flat.Reinsert.instDecidableWritable`](../frontier/Reinsert.lean#L69) (private) | §23 |
| [`Flat.Reinsert.Bank.set`](../frontier/Reinsert.lean#L71-L76) (private) · [statement](../frontier/Reinsert.lean#L71-L72) · [proof](../frontier/Reinsert.lean#L73-L76) | §23 |
| [`Flat.Reinsert.Run`](../frontier/Reinsert.lean#L78-L79) | §23 |
| [`Flat.Reinsert.jump`](../frontier/Reinsert.lean#L83-L85) (private) · [statement](../frontier/Reinsert.lean#L83-L84) · [proof](../frontier/Reinsert.lean#L85) | §23 |
| [`Flat.Reinsert.test`](../frontier/Reinsert.lean#L87-L91) (private) · [statement](../frontier/Reinsert.lean#L87-L88) · [proof](../frontier/Reinsert.lean#L89-L91) | §23 |
| [`Flat.Reinsert.skip`](../frontier/Reinsert.lean#L93-L97) (private) · [statement](../frontier/Reinsert.lean#L93-L94) · [proof](../frontier/Reinsert.lean#L95-L97) | §23 |
| [`Flat.Reinsert.load`](../frontier/Reinsert.lean#L99-L104) (private) · [statement](../frontier/Reinsert.lean#L99-L101) · [proof](../frontier/Reinsert.lean#L102-L104) | §23 |
| [`Flat.Reinsert.plus`](../frontier/Reinsert.lean#L106-L113) (private) · [statement](../frontier/Reinsert.lean#L106-L110) · [proof](../frontier/Reinsert.lean#L111-L113) | §23 |
| [`Flat.Reinsert.save`](../frontier/Reinsert.lean#L115-L120) (private) · [statement](../frontier/Reinsert.lean#L115-L118) · [proof](../frontier/Reinsert.lean#L119-L120) | §23 |
| [`Flat.Reinsert.copy`](../frontier/Reinsert.lean#L122-L127) (private) · [statement](../frontier/Reinsert.lean#L122-L125) · [proof](../frontier/Reinsert.lean#L126-L127) | §23 |
| [`Flat.Reinsert.fetch`](../frontier/Reinsert.lean#L131-L140) (private) · [statement](../frontier/Reinsert.lean#L131-L134) · [proof](../frontier/Reinsert.lean#L135-L140) | [reinsert L20](reinsert.tex#L20) |
| [`Flat.Reinsert.pivot`](../frontier/Reinsert.lean#L142-L152) (private) · [statement](../frontier/Reinsert.lean#L142-L144) · [proof](../frontier/Reinsert.lean#L145-L152) | §23 |
| [`Flat.Reinsert.mark`](../frontier/Reinsert.lean#L154-L168) (private) · [statement](../frontier/Reinsert.lean#L154-L157) · [proof](../frontier/Reinsert.lean#L158-L168) | §23 |
| [`Flat.Reinsert.emit`](../frontier/Reinsert.lean#L170-L183) (private) · [statement](../frontier/Reinsert.lean#L170-L173) · [proof](../frontier/Reinsert.lean#L174-L183) | §23 |
| [`Flat.Reinsert.Patched.mk`](../frontier/Reinsert.lean#L188) (private) | §23 |
| [`Flat.Reinsert.Patched`](../frontier/Reinsert.lean#L188-L191) (private) | §23 |
| [`Flat.Reinsert.Patched.casesOn`](../frontier/Reinsert.lean#L188-L191) (private) | §23 |
| [`Flat.Reinsert.Patched.rec`](../frontier/Reinsert.lean#L188-L191) (private) | §23 |
| [`Flat.Reinsert.Patched.recOn`](../frontier/Reinsert.lean#L188-L191) (private) | §23 |
| [`Flat.Reinsert.Patched.at_key`](../frontier/Reinsert.lean#L190) (private) | §23 |
| [`Flat.Reinsert.Patched.away`](../frontier/Reinsert.lean#L191) (private) | §23 |
| [`Flat.Reinsert.Patched.cons`](../frontier/Reinsert.lean#L193-L205) (private) · [statement](../frontier/Reinsert.lean#L193-L195) · [proof](../frontier/Reinsert.lean#L196-L205) | §23 |
| [`Flat.Reinsert.count_cons`](../frontier/Reinsert.lean#L207-L209) (private) · [statement](../frontier/Reinsert.lean#L207-L208) · [proof](../frontier/Reinsert.lean#L209) | §23 |
| [`Flat.Reinsert.insertScan`](../frontier/Reinsert.lean#L213-L254) (private) · [statement](../frontier/Reinsert.lean#L213-L222) · [proof](../frontier/Reinsert.lean#L223-L254) | §23 |
| [`Flat.Reinsert.justOne`](../frontier/Reinsert.lean#L256-L262) (private) · [statement](../frontier/Reinsert.lean#L256) · [proof](../frontier/Reinsert.lean#L257-L262) | §23 |
| [`Flat.Reinsert.listScan`](../frontier/Reinsert.lean#L265-L310) (private) · [statement](../frontier/Reinsert.lean#L265-L271) · [proof](../frontier/Reinsert.lean#L272-L310) | §23 |
| [`Flat.Reinsert.insertEntry`](../frontier/Reinsert.lean#L312-L313) | [reinsert L3](reinsert.tex#L3) |
| [`Flat.Reinsert.listEntry`](../frontier/Reinsert.lean#L315-L316) | [reinsert L3](reinsert.tex#L3) |
| [`Flat.Reinsert.enlarged`](../frontier/Reinsert.lean#L318-L319) | §23 |
| [`Flat.Reinsert.size`](../frontier/Reinsert.lean#L321) | §23 |
| [`Flat.Reinsert.insertTime`](../frontier/Reinsert.lean#L323-L324) | §23 |
| [`Flat.Reinsert.Prepared.mk`](../frontier/Reinsert.lean#L328) | §23 |
| [`Flat.Reinsert.Prepared`](../frontier/Reinsert.lean#L328-L335) | §23 |
| [`Flat.Reinsert.Prepared.casesOn`](../frontier/Reinsert.lean#L328-L335) | §23 |
| [`Flat.Reinsert.Prepared.rec`](../frontier/Reinsert.lean#L328-L335) | §23 |
| [`Flat.Reinsert.Prepared.recOn`](../frontier/Reinsert.lean#L328-L335) | §23 |
| [`Flat.Reinsert.Prepared.input`](../frontier/Reinsert.lean#L330) | §23 |
| [`Flat.Reinsert.Prepared.output`](../frontier/Reinsert.lean#L331) | §23 |
| [`Flat.Reinsert.Prepared.untouched`](../frontier/Reinsert.lean#L332) | §23 |
| [`Flat.Reinsert.Prepared.trace`](../frontier/Reinsert.lean#L333) | §23 |
| [`Flat.Reinsert.setup`](../frontier/Reinsert.lean#L337-L357) · [statement](../frontier/Reinsert.lean#L337-L341) · [proof](../frontier/Reinsert.lean#L342-L357) | [reinsert L46](reinsert.tex#L46), [reinsert L60](reinsert.tex#L60) |
| [`Flat.Reinsert.Prepared.halt`](../frontier/Reinsert.lean#L359-L378) · [statement](../frontier/Reinsert.lean#L359-L361) · [proof](../frontier/Reinsert.lean#L362-L378) | [reinsert L46](reinsert.tex#L46), [reinsert L60](reinsert.tex#L60) |
| [`Flat.Reinsert.Prepared.frame`](../frontier/Reinsert.lean#L380-L382) · [statement](../frontier/Reinsert.lean#L380-L381) · [proof](../frontier/Reinsert.lean#L382) | §23 |
| [`Flat.Reinsert.Prepared.fits`](../frontier/Reinsert.lean#L384-L392) · [statement](../frontier/Reinsert.lean#L384-L385) · [proof](../frontier/Reinsert.lean#L386-L392) | §23 |
| [`Flat.Reinsert.insert_bounded`](../frontier/Reinsert.lean#L395-L405) · [statement](../frontier/Reinsert.lean#L395-L399) · [proof](../frontier/Reinsert.lean#L400-L405) | [reinsert L114](reinsert.tex#L114) |
| [`Flat.Reinsert.stored`](../frontier/Reinsert.lean#L408) | §23 |
| [`Flat.Reinsert.Prepared.stored_eq`](../frontier/Reinsert.lean#L410-L415) · [statement](../frontier/Reinsert.lean#L410-L411) · [proof](../frontier/Reinsert.lean#L412-L415) | [reinsert L95](reinsert.tex#L95) |
| [`Flat.Reinsert.resume`](../frontier/Reinsert.lean#L420-L421) | [reinsert L99](reinsert.tex#L99) |
| [`Flat.Reinsert.Prepared.restoreOne`](../frontier/Reinsert.lean#L423-L445) · [statement](../frontier/Reinsert.lean#L423-L429) · [proof](../frontier/Reinsert.lean#L430-L445) | [reinsert L80](reinsert.tex#L80), [reinsert L87](reinsert.tex#L87) |
| [`Flat.Reinsert.keys`](../frontier/Reinsert.lean#L447) | §23 |
| [`Flat.Reinsert.listTime`](../frontier/Reinsert.lean#L449) | §23 |
| [`Flat.Reinsert.Extracted.mk`](../frontier/Reinsert.lean#L451) | §23 |
| [`Flat.Reinsert.Extracted`](../frontier/Reinsert.lean#L451-L457) | §23 |
| [`Flat.Reinsert.Extracted.casesOn`](../frontier/Reinsert.lean#L451-L457) | §23 |
| [`Flat.Reinsert.Extracted.rec`](../frontier/Reinsert.lean#L451-L457) | §23 |
| [`Flat.Reinsert.Extracted.recOn`](../frontier/Reinsert.lean#L451-L457) | §23 |
| [`Flat.Reinsert.Extracted.written`](../frontier/Reinsert.lean#L453) | §23 |
| [`Flat.Reinsert.Extracted.input`](../frontier/Reinsert.lean#L454) | §23 |
| [`Flat.Reinsert.Extracted.trace`](../frontier/Reinsert.lean#L455) | §23 |
| [`Flat.Reinsert.extract`](../frontier/Reinsert.lean#L460-L471) · [statement](../frontier/Reinsert.lean#L460-L462) · [proof](../frontier/Reinsert.lean#L463-L471) | [reinsert L23](reinsert.tex#L23), [reinsert L33](reinsert.tex#L33) |
| [`Flat.Reinsert.Extracted.halt`](../frontier/Reinsert.lean#L474-L482) · [statement](../frontier/Reinsert.lean#L474-L476) · [proof](../frontier/Reinsert.lean#L477-L482) | [reinsert L23](reinsert.tex#L23), [reinsert L33](reinsert.tex#L33) |
| [`Flat.Reinsert.list_bounded`](../frontier/Reinsert.lean#L485-L494) · [statement](../frontier/Reinsert.lean#L485-L488) · [proof](../frontier/Reinsert.lean#L489-L494) | [reinsert L113](reinsert.tex#L113) |
| [`Flat.Reinsert.Extracted.fits`](../frontier/Reinsert.lean#L497-L502) · [statement](../frontier/Reinsert.lean#L497-L500) · [proof](../frontier/Reinsert.lean#L501-L502) | §23 |
| [`Flat.Reinsert.Extracted.restore`](../frontier/Reinsert.lean#L504-L515) · [statement](../frontier/Reinsert.lean#L504-L510) · [proof](../frontier/Reinsert.lean#L511-L515) | [reinsert L80](reinsert.tex#L80), [reinsert L87](reinsert.tex#L87) |

### [Isolate](../frontier/Isolate.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Isolate.program`](../frontier/Isolate.lean#L19-L30) | §23 |
| [`Flat.Isolate.fixed`](../frontier/Isolate.lean#L32-L35) · [statement](../frontier/Isolate.lean#L32) · [proof](../frontier/Isolate.lean#L33-L35) | [isolate L25](isolate.tex#L25), [isolate L38](isolate.tex#L38) |
| [`Flat.Isolate.Bank.mk`](../frontier/Isolate.lean#L37) | §23 |
| [`Flat.Isolate.Bank.mk.noConfusion`](../frontier/Isolate.lean#L37) | §23 |
| [`Flat.Isolate.Bank`](../frontier/Isolate.lean#L37-L48) | §23 |
| [`Flat.Isolate.Bank.casesOn`](../frontier/Isolate.lean#L37-L48) | §23 |
| [`Flat.Isolate.Bank.noConfusion`](../frontier/Isolate.lean#L37-L48) | §23 |
| [`Flat.Isolate.Bank.rec`](../frontier/Isolate.lean#L37-L48) | §23 |
| [`Flat.Isolate.Bank.recOn`](../frontier/Isolate.lean#L37-L48) | §23 |
| [`Flat.Isolate.Bank.mem`](../frontier/Isolate.lean#L38) | §23 |
| [`Flat.Isolate.Bank.p`](../frontier/Isolate.lean#L39) | §23 |
| [`Flat.Isolate.Bank.f`](../frontier/Isolate.lean#L40) | §23 |
| [`Flat.Isolate.Bank.base`](../frontier/Isolate.lean#L41) | §23 |
| [`Flat.Isolate.Bank.stride`](../frontier/Isolate.lean#L42) | §23 |
| [`Flat.Isolate.Bank.v`](../frontier/Isolate.lean#L43) | §23 |
| [`Flat.Isolate.Bank.i`](../frontier/Isolate.lean#L44) | §23 |
| [`Flat.Isolate.Bank.e`](../frontier/Isolate.lean#L45) | §23 |
| [`Flat.Isolate.Bank.j`](../frontier/Isolate.lean#L46) | §23 |
| [`Flat.Isolate.Bank.x`](../frontier/Isolate.lean#L47) | §23 |
| [`Flat.Isolate.Bank.y`](../frontier/Isolate.lean#L48) | §23 |
| [`Flat.Isolate.Bank.data`](../frontier/Isolate.lean#L50-L51) | §23 |
| [`Flat.Isolate.Bank.put`](../frontier/Isolate.lean#L53-L63) (private) | §23 |
| [`Flat.Isolate.Bank.set`](../frontier/Isolate.lean#L65-L71) (private) · [statement](../frontier/Isolate.lean#L65-L67) · [proof](../frontier/Isolate.lean#L68-L71) | §23 |
| [`Flat.Isolate.Run`](../frontier/Isolate.lean#L73-L74) | §23 |
| [`Flat.Isolate.test`](../frontier/Isolate.lean#L78-L82) (private) · [statement](../frontier/Isolate.lean#L78-L79) · [proof](../frontier/Isolate.lean#L80-L82) | §23 |
| [`Flat.Isolate.skip`](../frontier/Isolate.lean#L84-L88) (private) · [statement](../frontier/Isolate.lean#L84-L85) · [proof](../frontier/Isolate.lean#L86-L88) | §23 |
| [`Flat.Isolate.load`](../frontier/Isolate.lean#L90-L95) (private) · [statement](../frontier/Isolate.lean#L90-L92) · [proof](../frontier/Isolate.lean#L93-L95) | §23 |
| [`Flat.Isolate.plus`](../frontier/Isolate.lean#L97-L103) (private) · [statement](../frontier/Isolate.lean#L97-L101) · [proof](../frontier/Isolate.lean#L102-L103) | §23 |
| [`Flat.Isolate.save`](../frontier/Isolate.lean#L105-L110) (private) · [statement](../frontier/Isolate.lean#L105-L108) · [proof](../frontier/Isolate.lean#L109-L110) | §23 |
| [`Flat.Isolate.beginPair`](../frontier/Isolate.lean#L114-L121) (private) · [statement](../frontier/Isolate.lean#L114-L116) · [proof](../frontier/Isolate.lean#L117-L121) | §23 |
| [`Flat.Isolate.retain`](../frontier/Isolate.lean#L123-L132) (private) · [statement](../frontier/Isolate.lean#L123-L125) · [proof](../frontier/Isolate.lean#L126-L132) | §23 |
| [`Flat.Isolate.reject`](../frontier/Isolate.lean#L134-L139) (private) · [statement](../frontier/Isolate.lean#L134-L135) · [proof](../frontier/Isolate.lean#L136-L139) | §23 |
| [`Flat.Isolate.pair`](../frontier/Isolate.lean#L141-L147) (private) · [statement](../frontier/Isolate.lean#L141) · [proof](../frontier/Isolate.lean#L142-L147) | §23 |
| [`Flat.Isolate.keep`](../frontier/Isolate.lean#L151) | §23 |
| [`Flat.Isolate.scan`](../frontier/Isolate.lean#L153-L195) (private) · [statement](../frontier/Isolate.lean#L153-L159) · [proof](../frontier/Isolate.lean#L160-L195) | [isolate L56](isolate.tex#L56) |
| [`Flat.Isolate.slot`](../frontier/Isolate.lean#L198-L199) | [isolate L13](isolate.tex#L13) |
| [`Flat.Isolate.slot_length`](../frontier/Isolate.lean#L202-L203) · [statement](../frontier/Isolate.lean#L202-L203) · [proof](../frontier/Isolate.lean#L203) | §23 |
| [`Flat.Isolate.next`](../frontier/Isolate.lean#L205) | §23 |
| [`Flat.Isolate.next_vertices`](../frontier/Isolate.lean#L207-L208) · [statement](../frontier/Isolate.lean#L207) · [proof](../frontier/Isolate.lean#L208) | §23 |
| [`Flat.Isolate.next_arcs`](../frontier/Isolate.lean#L210-L212) · [statement](../frontier/Isolate.lean#L210) · [proof](../frontier/Isolate.lean#L211-L212) | §23 |
| [`Flat.Isolate.next_le`](../frontier/Isolate.lean#L214-L216) · [statement](../frontier/Isolate.lean#L214) · [proof](../frontier/Isolate.lean#L215-L216) | §23 |
| [`Flat.Isolate.start`](../frontier/Isolate.lean#L218-L227) (private) · [statement](../frontier/Isolate.lean#L218-L220) · [proof](../frontier/Isolate.lean#L221-L227) | §23 |
| [`Flat.Isolate.close`](../frontier/Isolate.lean#L229-L233) (private) · [statement](../frontier/Isolate.lean#L229-L231) · [proof](../frontier/Isolate.lean#L232-L233) | §23 |
| [`Flat.Isolate.header`](../frontier/Isolate.lean#L235-L244) (private) · [statement](../frontier/Isolate.lean#L235-L236) · [proof](../frontier/Isolate.lean#L237-L244) | §23 |
| [`Flat.Isolate.isolate`](../frontier/Isolate.lean#L247-L265) · [statement](../frontier/Isolate.lean#L247-L253) · [proof](../frontier/Isolate.lean#L254-L265) | [isolate L63](isolate.tex#L63) |
| [`Flat.Isolate.graphAt`](../frontier/Isolate.lean#L269-L270) | [isolate L13](isolate.tex#L13) |
| [`Flat.Isolate.graphAt_vertices`](../frontier/Isolate.lean#L272-L279) · [statement](../frontier/Isolate.lean#L272-L273) · [proof](../frontier/Isolate.lean#L274-L279) | [isolate L68](isolate.tex#L68) |
| [`Flat.Isolate.graphAt_le`](../frontier/Isolate.lean#L281-L288) · [statement](../frontier/Isolate.lean#L281-L282) · [proof](../frontier/Isolate.lean#L283-L288) | §23 |
| [`Flat.Isolate.Saved`](../frontier/Isolate.lean#L290-L292) | [isolate L13](isolate.tex#L13) |
| [`Flat.Isolate.cost`](../frontier/Isolate.lean#L294-L296) | §23 |
| [`Flat.Isolate.indexed`](../frontier/Isolate.lean#L298-L300) | §23 |
| [`Flat.Isolate.cost_le`](../frontier/Isolate.lean#L302-L309) · [statement](../frontier/Isolate.lean#L302-L303) · [proof](../frontier/Isolate.lean#L304-L309) | [isolate L119](isolate.tex#L119) |
| [`Flat.Isolate.cost_length`](../frontier/Isolate.lean#L311-L320) · [statement](../frontier/Isolate.lean#L311-L312) · [proof](../frontier/Isolate.lean#L313-L320) | [isolate L93](isolate.tex#L93) |
| [`Flat.Isolate.descend`](../frontier/Isolate.lean#L322-L371) (private) · [statement](../frontier/Isolate.lean#L322-L329) · [proof](../frontier/Isolate.lean#L330-L371) | §23 |
| [`Flat.Isolate.entry`](../frontier/Isolate.lean#L373) | [isolate L21](isolate.tex#L21) |
| [`Flat.Isolate.Descent.mk`](../frontier/Isolate.lean#L375) | §23 |
| [`Flat.Isolate.Descent`](../frontier/Isolate.lean#L375-L382) | §23 |
| [`Flat.Isolate.Descent.casesOn`](../frontier/Isolate.lean#L375-L382) | §23 |
| [`Flat.Isolate.Descent.rec`](../frontier/Isolate.lean#L375-L382) | §23 |
| [`Flat.Isolate.Descent.recOn`](../frontier/Isolate.lean#L375-L382) | §23 |
| [`Flat.Isolate.Descent.saved`](../frontier/Isolate.lean#L377) | §23 |
| [`Flat.Isolate.Descent.frame`](../frontier/Isolate.lean#L378) | §23 |
| [`Flat.Isolate.Descent.trace`](../frontier/Isolate.lean#L379) | §23 |
| [`Flat.Isolate.Descent.halt`](../frontier/Isolate.lean#L381) | §23 |
| [`Flat.Isolate.execute`](../frontier/Isolate.lean#L384-L395) · [statement](../frontier/Isolate.lean#L384-L388) · [proof](../frontier/Isolate.lean#L389-L395) | [isolate L25](isolate.tex#L25), [isolate L38](isolate.tex#L38) |
| [`Flat.Isolate.frames`](../frontier/Isolate.lean#L401-L403) | §23 |
| [`Flat.Isolate.frames_length`](../frontier/Isolate.lean#L405-L409) · [statement](../frontier/Isolate.lean#L405-L406) · [proof](../frontier/Isolate.lean#L407-L409) | §23 |
| [`Flat.Isolate.frames_get`](../frontier/Isolate.lean#L411-L418) · [statement](../frontier/Isolate.lean#L411-L412) · [proof](../frontier/Isolate.lean#L413-L418) | [isolate L70](isolate.tex#L70) |
| [`Flat.Isolate.Descent.recover`](../frontier/Isolate.lean#L422-L432) · [statement](../frontier/Isolate.lean#L422-L428) · [proof](../frontier/Isolate.lean#L429-L432) | [isolate L25](isolate.tex#L25), [isolate L38](isolate.tex#L38) |
| [`Flat.Isolate.Solver`](../frontier/Isolate.lean#L434-L435) | §23 |
| [`Flat.Isolate.unwind`](../frontier/Isolate.lean#L439-L447) | [isolate L97](isolate.tex#L97) |
| [`Flat.Isolate.restore_eq`](../frontier/Isolate.lean#L451-L463) · [statement](../frontier/Isolate.lean#L451-L453) · [proof](../frontier/Isolate.lean#L454-L463) | [isolate L124](isolate.tex#L124) |
| [`Flat.Isolate.charge`](../frontier/Isolate.lean#L465-L466) | §23 |
| [`Flat.Isolate.charge_le`](../frontier/Isolate.lean#L468-L479) · [statement](../frontier/Isolate.lean#L468-L469) · [proof](../frontier/Isolate.lean#L470-L479) | §23 |
| [`Flat.Isolate.stride`](../frontier/Isolate.lean#L481) | §23 |
| [`Flat.Isolate.width`](../frontier/Isolate.lean#L482) | §23 |
| [`Flat.Isolate.room`](../frontier/Isolate.lean#L486-L496) · [statement](../frontier/Isolate.lean#L486-L487) · [proof](../frontier/Isolate.lean#L488-L496) | §23 |
| [`Flat.Isolate.room_list`](../frontier/Isolate.lean#L499-L506) · [statement](../frontier/Isolate.lean#L499-L502) · [proof](../frontier/Isolate.lean#L503-L506) | [isolate L75](isolate.tex#L75), [isolate L83](isolate.tex#L83) |
| [`Flat.Isolate.bounded`](../frontier/Isolate.lean#L509-L517) · [statement](../frontier/Isolate.lean#L509-L512) · [proof](../frontier/Isolate.lean#L513-L517) | [isolate L75](isolate.tex#L75), [isolate L83](isolate.tex#L83) |
| [`Flat.Isolate.Descent.fits`](../frontier/Isolate.lean#L519-L523) · [statement](../frontier/Isolate.lean#L519-L521) · [proof](../frontier/Isolate.lean#L522-L523) | §23 |
| [`Flat.Isolate.Descent.run_length`](../frontier/Isolate.lean#L526-L530) · [statement](../frontier/Isolate.lean#L526-L528) · [proof](../frontier/Isolate.lean#L529-L530) | [isolate L75](isolate.tex#L75), [isolate L83](isolate.tex#L83) |
| [`Flat.Isolate.trials`](../frontier/Isolate.lean#L534-L543) | [isolate L97](isolate.tex#L97) |
| [`Flat.Isolate.trials_eq`](../frontier/Isolate.lean#L545-L562) · [statement](../frontier/Isolate.lean#L545-L547) · [proof](../frontier/Isolate.lean#L548-L562) | [isolate L135](isolate.tex#L135) |
| [`Flat.Isolate.restoreCharge`](../frontier/Isolate.lean#L564-L566) | [isolate L97](isolate.tex#L97) |
| [`Flat.Isolate.restore_val`](../frontier/Isolate.lean#L568-L570) · [statement](../frontier/Isolate.lean#L568-L569) · [proof](../frontier/Isolate.lean#L570) | §23 |
| [`Flat.Isolate.restoreCharge_le`](../frontier/Isolate.lean#L572-L577) · [statement](../frontier/Isolate.lean#L572-L573) · [proof](../frontier/Isolate.lean#L574-L577) | [isolate L108](isolate.tex#L108), [isolate L116](isolate.tex#L116) |
| [`Flat.Isolate.execute_restore`](../frontier/Isolate.lean#L581-L598) · [statement](../frontier/Isolate.lean#L581-L592) · [proof](../frontier/Isolate.lean#L593-L598) | [isolate L108](isolate.tex#L108), [isolate L116](isolate.tex#L116) |

### [Slots](../frontier/Slots.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.stride`](../frontier/Slots.lean#L16) | [slots L13](slots.tex#L13) |
| [`Flat.Slots.width`](../frontier/Slots.lean#L18) | [slots L13](slots.tex#L13) |
| [`Flat.Slots.room`](../frontier/Slots.lean#L20-L29) · [statement](../frontier/Slots.lean#L20-L21) · [proof](../frontier/Slots.lean#L22-L29) | [guessinput L49](guessinput.tex#L49), [schedule L127](schedule.tex#L127) |
| [`Flat.Slots.capacity`](../frontier/Slots.lean#L31-L34) · [statement](../frontier/Slots.lean#L31) · [proof](../frontier/Slots.lean#L32-L34) | [schedule L128](schedule.tex#L128) |
| [`Flat.Slots.Keep`](../frontier/Slots.lean#L36) | §23 |
| [`Flat.Slots.WritesIn`](../frontier/Slots.lean#L38-L39) | §23 |
| [`Flat.Slots.Keep.refl`](../frontier/Slots.lean#L41) · [statement](../frontier/Slots.lean#L41) · [proof](../frontier/Slots.lean#L41) | §23 |
| [`Flat.Slots.Keep.trans`](../frontier/Slots.lean#L43-L44) · [statement](../frontier/Slots.lean#L43) · [proof](../frontier/Slots.lean#L44) | §23 |
| [`Flat.Slots.Keep.sub`](../frontier/Slots.lean#L46-L47) · [statement](../frontier/Slots.lean#L46) · [proof](../frontier/Slots.lean#L47) | §23 |
| [`Flat.Slots.WritesIn.keep`](../frontier/Slots.lean#L49-L50) · [statement](../frontier/Slots.lean#L49) · [proof](../frontier/Slots.lean#L50) | §23 |
| [`Flat.Slots.WritesIn.trans`](../frontier/Slots.lean#L52-L53) · [statement](../frontier/Slots.lean#L52) · [proof](../frontier/Slots.lean#L53) | §23 |
| [`Flat.Slots.WritesIn.widen`](../frontier/Slots.lean#L55-L56) · [statement](../frontier/Slots.lean#L55) · [proof](../frontier/Slots.lean#L56) | §23 |
| [`Flat.Slots.Words`](../frontier/Slots.lean#L58) | §23 |
| [`Flat.Slots.BankAt`](../frontier/Slots.lean#L60-L61) | §23 |
| [`Flat.Slots.BankAt.frame`](../frontier/Slots.lean#L63-L65) · [statement](../frontier/Slots.lean#L63-L64) · [proof](../frontier/Slots.lean#L65) | §23 |
| [`Flat.Slots.GraphAt`](../frontier/Slots.lean#L67-L68) | §23 |
| [`Flat.Slots.GraphAt.diagonal`](../frontier/Slots.lean#L70-L72) · [statement](../frontier/Slots.lean#L70-L71) · [proof](../frontier/Slots.lean#L72) | §23 |
| [`Flat.Slots.length_le`](../frontier/Slots.lean#L74-L75) · [statement](../frontier/Slots.lean#L74-L75) · [proof](../frontier/Slots.lean#L75) | [slots L37](slots.tex#L37) |
| [`Flat.Slots.Snapshot.mk`](../frontier/Slots.lean#L77) | §23 |
| [`Flat.Slots.Snapshot`](../frontier/Slots.lean#L77-L82) | [slots L13](slots.tex#L13) |
| [`Flat.Slots.Snapshot.casesOn`](../frontier/Slots.lean#L77-L82) | §23 |
| [`Flat.Slots.Snapshot.rec`](../frontier/Slots.lean#L77-L82) | §23 |
| [`Flat.Slots.Snapshot.recOn`](../frontier/Slots.lean#L77-L82) | §23 |
| [`Flat.Slots.Snapshot.a`](../frontier/Slots.lean#L79) | §23 |
| [`Flat.Slots.Snapshot.b`](../frontier/Slots.lean#L80) | §23 |
| [`Flat.Slots.Snapshot.sep`](../frontier/Slots.lean#L81) | §23 |
| [`Flat.Slots.Snapshot.records`](../frontier/Slots.lean#L82) | §23 |
| [`Flat.Slots.Snapshot.graph`](../frontier/Slots.lean#L84-L86) · [statement](../frontier/Slots.lean#L84-L85) · [proof](../frontier/Slots.lean#L86) | §23 |
| [`Flat.Slots.Snapshot.small`](../frontier/Slots.lean#L88-L90) · [statement](../frontier/Slots.lean#L88-L89) · [proof](../frontier/Slots.lean#L90) | §23 |
| [`Flat.Slots.Snapshot.survives`](../frontier/Slots.lean#L92-L97) · [statement](../frontier/Slots.lean#L92-L95) · [proof](../frontier/Slots.lean#L96-L97) | §23 |
| [`Flat.Slots.Snapshot.frame`](../frontier/Slots.lean#L99-L102) · [statement](../frontier/Slots.lean#L99-L101) · [proof](../frontier/Slots.lean#L102) | §23 |
| [`Flat.Slots.Snapshot.active`](../frontier/Slots.lean#L104-L111) · [statement](../frontier/Slots.lean#L104-L105) · [proof](../frontier/Slots.lean#L106-L111) | §23 |
| [`Flat.Slots.pack_fits`](../frontier/Slots.lean#L113-L122) · [statement](../frontier/Slots.lean#L113-L114) · [proof](../frontier/Slots.lean#L115-L122) | §23 |
| [`Flat.Slots.small`](../frontier/Slots.lean#L124-L138) · [statement](../frontier/Slots.lean#L124-L125) · [proof](../frontier/Slots.lean#L126-L138) | §23 |
| [`Flat.Slots.put`](../frontier/Slots.lean#L142-L145) | [publish L21](publish.tex#L21), [publish L38](publish.tex#L38) |
| [`Flat.Slots.put_spec`](../frontier/Slots.lean#L147-L165) · [statement](../frontier/Slots.lean#L147-L150) · [proof](../frontier/Slots.lean#L151-L165) | [publish L25](publish.tex#L25) |

### [Transfer](../frontier/Transfer.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.Moves`](../frontier/Transfer.lean#L14-L22) | [schedule L3](schedule.tex#L3) |
| [`Flat.Slots.Moves.casesOn`](../frontier/Transfer.lean#L14-L22) | §23 |
| [`Flat.Slots.Moves.rec`](../frontier/Transfer.lean#L14-L22) | §23 |
| [`Flat.Slots.Moves.recOn`](../frontier/Transfer.lean#L14-L22) | §23 |
| [`Flat.Slots.Moves.nil`](../frontier/Transfer.lean#L15) | §23 |
| [`Flat.Slots.Moves.block`](../frontier/Transfer.lean#L16-L17) | §23 |
| [`Flat.Slots.Moves.bank`](../frontier/Transfer.lean#L18-L20) | §23 |
| [`Flat.Slots.Moves.seq`](../frontier/Transfer.lean#L21-L22) | §23 |
| [`Flat.Slots.Moves.fits`](../frontier/Transfer.lean#L24-L30) · [statement](../frontier/Transfer.lean#L24-L25) · [proof](../frontier/Transfer.lean#L26-L30) | §23 |
| [`Flat.Slots.Shift.mk`](../frontier/Transfer.lean#L33) | §23 |
| [`Flat.Slots.Shift`](../frontier/Transfer.lean#L33-L36) | §23 |
| [`Flat.Slots.Shift.casesOn`](../frontier/Transfer.lean#L33-L36) | §23 |
| [`Flat.Slots.Shift.rec`](../frontier/Transfer.lean#L33-L36) | §23 |
| [`Flat.Slots.Shift.recOn`](../frontier/Transfer.lean#L33-L36) | §23 |
| [`Flat.Slots.Shift.run`](../frontier/Transfer.lean#L34) | §23 |
| [`Flat.Slots.Shift.frame`](../frontier/Transfer.lean#L35) | §23 |
| [`Flat.Slots.Shift.middle`](../frontier/Transfer.lean#L36) | §23 |
| [`Flat.Slots.price`](../frontier/Transfer.lean#L38) | §23 |
| [`Flat.Slots.send`](../frontier/Transfer.lean#L40-L49) (private) · [statement](../frontier/Transfer.lean#L40-L45) · [proof](../frontier/Transfer.lean#L46-L49) | §23 |
| [`Flat.Slots.Snapshot.transfer`](../frontier/Transfer.lean#L51-L88) · [statement](../frontier/Transfer.lean#L51-L55) · [proof](../frontier/Transfer.lean#L56-L88) | [schedule L12](schedule.tex#L12), [schedule L21](schedule.tex#L21) |

### [Replies](../frontier/Replies.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.Reply`](../frontier/Replies.lean#L11-L12) | [schedule L3](schedule.tex#L3) |
| [`Flat.Slots.Reply.frame`](../frontier/Replies.lean#L14-L16) · [statement](../frontier/Replies.lean#L14-L15) · [proof](../frontier/Replies.lean#L16) | §23 |
| [`Flat.Slots.spill`](../frontier/Replies.lean#L18-L31) · [statement](../frontier/Replies.lean#L18-L23) · [proof](../frontier/Replies.lean#L24-L31) | [schedule L12](schedule.tex#L12), [schedule L21](schedule.tex#L21) |
| [`Flat.Slots.publish`](../frontier/Replies.lean#L34-L36) | §23 |
| [`Flat.Slots.published`](../frontier/Replies.lean#L38-L46) · [statement](../frontier/Replies.lean#L38-L41) · [proof](../frontier/Replies.lean#L42-L46) | §23 |
| [`Flat.Slots.Space.mk`](../frontier/Replies.lean#L49) | §23 |
| [`Flat.Slots.Space`](../frontier/Replies.lean#L49-L52) | §23 |
| [`Flat.Slots.Space.casesOn`](../frontier/Replies.lean#L49-L52) | §23 |
| [`Flat.Slots.Space.rec`](../frontier/Replies.lean#L49-L52) | §23 |
| [`Flat.Slots.Space.recOn`](../frontier/Replies.lean#L49-L52) | §23 |
| [`Flat.Slots.Space.pos`](../frontier/Replies.lean#L50) | §23 |
| [`Flat.Slots.Space.above`](../frontier/Replies.lean#L51) | §23 |
| [`Flat.Slots.Space.room`](../frontier/Replies.lean#L52) | §23 |
| [`Flat.Slots.Space.enough`](../frontier/Replies.lean#L54-L55) · [statement](../frontier/Replies.lean#L54) · [proof](../frontier/Replies.lean#L55) | §23 |
| [`Flat.Slots.Space.one`](../frontier/Replies.lean#L57-L58) · [statement](../frontier/Replies.lean#L57) · [proof](../frontier/Replies.lean#L58) | §23 |
| [`Flat.Slots.Space.small`](../frontier/Replies.lean#L60-L61) · [statement](../frontier/Replies.lean#L60) · [proof](../frontier/Replies.lean#L61) | §23 |
| [`Flat.Slots.Space.load`](../frontier/Replies.lean#L63-L74) · [statement](../frontier/Replies.lean#L63-L67) · [proof](../frontier/Replies.lean#L68-L74) | §23 |
| [`Flat.Slots.Space.answer`](../frontier/Replies.lean#L76-L85) · [statement](../frontier/Replies.lean#L76-L82) · [proof](../frontier/Replies.lean#L83-L85) | §23 |

### [PackRoot](../frontier/PackRoot.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.PackRoot.program`](../frontier/PackRoot.lean#L23-L51) | [packroot L3](packroot.tex#L3) |
| [`Flat.PackRoot.fixed`](../frontier/PackRoot.lean#L53-L56) · [statement](../frontier/PackRoot.lean#L53) · [proof](../frontier/PackRoot.lean#L54-L56) | [packroot L25](packroot.tex#L25) |
| [`Flat.PackRoot.cost`](../frontier/PackRoot.lean#L58) | §23 |
| [`Flat.PackRoot.cost_le`](../frontier/PackRoot.lean#L60) · [statement](../frontier/PackRoot.lean#L60) · [proof](../frontier/PackRoot.lean#L60) | [packroot L13](packroot.tex#L13), [packroot L23](packroot.tex#L23) |
| [`Flat.PackRoot.move`](../frontier/PackRoot.lean#L64-L67) (private) | §23 |
| [`Flat.PackRoot.shift`](../frontier/PackRoot.lean#L69) (private) | §23 |
| [`Flat.PackRoot.shifted`](../frontier/PackRoot.lean#L71-L74) (private) | §23 |
| [`Flat.PackRoot.fetch`](../frontier/PackRoot.lean#L76-L81) (private) · [statement](../frontier/PackRoot.lean#L76-L77) · [proof](../frontier/PackRoot.lean#L78-L81) | §23 |
| [`Flat.PackRoot.translated`](../frontier/PackRoot.lean#L83-L93) (private) · [statement](../frontier/PackRoot.lean#L83-L84) · [proof](../frontier/PackRoot.lean#L85-L93) | §23 |
| [`Flat.PackRoot.embed`](../frontier/PackRoot.lean#L97-L112) (private) · [statement](../frontier/PackRoot.lean#L97-L98) · [proof](../frontier/PackRoot.lean#L99-L112) | §23 |
| [`Flat.PackRoot.assign`](../frontier/PackRoot.lean#L114-L117) (private) · [statement](../frontier/PackRoot.lean#L114-L116) · [proof](../frontier/PackRoot.lean#L117) | §23 |
| [`Flat.PackRoot.get`](../frontier/PackRoot.lean#L119-L123) (private) · [statement](../frontier/PackRoot.lean#L119-L121) · [proof](../frontier/PackRoot.lean#L122-L123) | §23 |
| [`Flat.PackRoot.copyReg`](../frontier/PackRoot.lean#L125-L128) (private) · [statement](../frontier/PackRoot.lean#L125-L127) · [proof](../frontier/PackRoot.lean#L128) | §23 |
| [`Flat.PackRoot.calcWord`](../frontier/PackRoot.lean#L130-L135) (private) · [statement](../frontier/PackRoot.lean#L130-L133) · [proof](../frontier/PackRoot.lean#L134-L135) | §23 |
| [`Flat.PackRoot.last`](../frontier/PackRoot.lean#L137-L140) (private) · [statement](../frontier/PackRoot.lean#L137-L138) · [proof](../frontier/PackRoot.lean#L139-L140) | §23 |
| [`Flat.PackRoot.first`](../frontier/PackRoot.lean#L142-L174) (private) · [statement](../frontier/PackRoot.lean#L142-L146) · [proof](../frontier/PackRoot.lean#L147-L174) | §23 |
| [`Flat.PackRoot.second`](../frontier/PackRoot.lean#L176-L195) (private) · [statement](../frontier/PackRoot.lean#L176-L179) · [proof](../frontier/PackRoot.lean#L180-L195) | §23 |
| [`Flat.PackRoot.third`](../frontier/PackRoot.lean#L197-L211) (private) · [statement](../frontier/PackRoot.lean#L197-L200) · [proof](../frontier/PackRoot.lean#L201-L211) | §23 |
| [`Flat.PackRoot.store`](../frontier/PackRoot.lean#L213-L217) (private) · [statement](../frontier/PackRoot.lean#L213-L216) · [proof](../frontier/PackRoot.lean#L217) | §23 |
| [`Flat.PackRoot.pair`](../frontier/PackRoot.lean#L219-L237) (private) · [statement](../frontier/PackRoot.lean#L219-L221) · [proof](../frontier/PackRoot.lean#L222-L237) | §23 |
| [`Flat.PackRoot.pair_written`](../frontier/PackRoot.lean#L239-L246) (private) · [statement](../frontier/PackRoot.lean#L239-L240) · [proof](../frontier/PackRoot.lean#L241-L246) | §23 |
| [`Flat.PackRoot.diagonal`](../frontier/PackRoot.lean#L248-L277) · [statement](../frontier/PackRoot.lean#L248-L253) · [proof](../frontier/PackRoot.lean#L254-L277) | §23 |
| [`Flat.PackRoot.endpoints_at`](../frontier/PackRoot.lean#L279-L284) · [statement](../frontier/PackRoot.lean#L279-L280) · [proof](../frontier/PackRoot.lean#L281-L284) | [packroot L29](packroot.tex#L29) |
| [`Flat.PackRoot.arcs_eq`](../frontier/PackRoot.lean#L286-L291) · [statement](../frontier/PackRoot.lean#L286-L287) · [proof](../frontier/PackRoot.lean#L288-L291) | [packroot L29](packroot.tex#L29) |
| [`Flat.PackRoot.input_fits`](../frontier/PackRoot.lean#L293-L295) · [statement](../frontier/PackRoot.lean#L293-L294) · [proof](../frontier/PackRoot.lean#L295) | [packroot L54](packroot.tex#L54) |
| [`Flat.PackRoot.bounded`](../frontier/PackRoot.lean#L297-L299) · [statement](../frontier/PackRoot.lean#L297-L299) · [proof](../frontier/PackRoot.lean#L299) | [packroot L56](packroot.tex#L56) |
| [`Flat.PackRoot.room`](../frontier/PackRoot.lean#L301-L304) · [statement](../frontier/PackRoot.lean#L301) · [proof](../frontier/PackRoot.lean#L302-L304) | [packroot L54](packroot.tex#L54) |
| [`Flat.PackRoot.Built.mk`](../frontier/PackRoot.lean#L308) | §23 |
| [`Flat.PackRoot.Built`](../frontier/PackRoot.lean#L308-L314) | [packroot L3](packroot.tex#L3) |
| [`Flat.PackRoot.Built.casesOn`](../frontier/PackRoot.lean#L308-L314) | §23 |
| [`Flat.PackRoot.Built.rec`](../frontier/PackRoot.lean#L308-L314) | §23 |
| [`Flat.PackRoot.Built.recOn`](../frontier/PackRoot.lean#L308-L314) | §23 |
| [`Flat.PackRoot.Built.trace`](../frontier/PackRoot.lean#L309) | §23 |
| [`Flat.PackRoot.Built.frame`](../frontier/PackRoot.lean#L312) | §23 |
| [`Flat.PackRoot.Built.halt`](../frontier/PackRoot.lean#L318-L327) · [statement](../frontier/PackRoot.lean#L318-L321) · [proof](../frontier/PackRoot.lean#L322-L327) | [packroot L13](packroot.tex#L13), [packroot L23](packroot.tex#L23) |
| [`Flat.PackRoot.Built.words`](../frontier/PackRoot.lean#L329-L330) · [statement](../frontier/PackRoot.lean#L329) · [proof](../frontier/PackRoot.lean#L330) | §23 |
| [`Flat.PackRoot.build`](../frontier/PackRoot.lean#L332-L376) · [statement](../frontier/PackRoot.lean#L332-L334) · [proof](../frontier/PackRoot.lean#L335-L376) | [packroot L13](packroot.tex#L13), [packroot L23](packroot.tex#L23) |

### [GuessInput](../frontier/GuessInput.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.GuessInput.regs`](../frontier/GuessInput.lean#L24-L25) (private) | §23 |
| [`Flat.GuessInput.Run`](../frontier/GuessInput.lean#L27-L28) (private) | §23 |
| [`Flat.GuessInput.test`](../frontier/GuessInput.lean#L30-L34) (private) · [statement](../frontier/GuessInput.lean#L30-L31) · [proof](../frontier/GuessInput.lean#L32-L34) | §23 |
| [`Flat.GuessInput.skip`](../frontier/GuessInput.lean#L36-L40) (private) · [statement](../frontier/GuessInput.lean#L36-L37) · [proof](../frontier/GuessInput.lean#L38-L40) | §23 |
| [`Flat.GuessInput.load`](../frontier/GuessInput.lean#L42-L46) (private) · [statement](../frontier/GuessInput.lean#L42-L44) · [proof](../frontier/GuessInput.lean#L45-L46) | §23 |
| [`Flat.GuessInput.add`](../frontier/GuessInput.lean#L48-L53) (private) · [statement](../frontier/GuessInput.lean#L48-L51) · [proof](../frontier/GuessInput.lean#L52-L53) | §23 |
| [`Flat.GuessInput.last`](../frontier/GuessInput.lean#L55-L58) (private) · [statement](../frontier/GuessInput.lean#L55-L56) · [proof](../frontier/GuessInput.lean#L57-L58) | §23 |
| [`Flat.GuessInput.readBit`](../frontier/GuessInput.lean#L60-L72) (private) · [statement](../frontier/GuessInput.lean#L60-L62) · [proof](../frontier/GuessInput.lean#L63-L72) | §23 |
| [`Flat.GuessInput.appendKey`](../frontier/GuessInput.lean#L74-L85) (private) · [statement](../frontier/GuessInput.lean#L74-L76) · [proof](../frontier/GuessInput.lean#L77-L85) | §23 |
| [`Flat.GuessInput.single`](../frontier/GuessInput.lean#L87-L93) (private) · [statement](../frontier/GuessInput.lean#L87) · [proof](../frontier/GuessInput.lean#L88-L93) | §23 |
| [`Flat.GuessInput.lowScan`](../frontier/GuessInput.lean#L95-L147) (private) · [statement](../frontier/GuessInput.lean#L95-L102) · [proof](../frontier/GuessInput.lean#L103-L147) | §23 |
| [`Flat.GuessInput.extract_separated`](../frontier/GuessInput.lean#L150-L162) · [statement](../frontier/GuessInput.lean#L150-L153) · [proof](../frontier/GuessInput.lean#L154-L162) | [guessinput L30](guessinput.tex#L30) |
| [`Flat.GuessInput.time_le`](../frontier/GuessInput.lean#L168-L173) · [statement](../frontier/GuessInput.lean#L168-L169) · [proof](../frontier/GuessInput.lean#L170-L173) | §23 |
| [`Flat.GuessInput.Ready.mk`](../frontier/GuessInput.lean#L177) | §23 |
| [`Flat.GuessInput.Ready`](../frontier/GuessInput.lean#L177-L194) | [guessinput L3](guessinput.tex#L3) |
| [`Flat.GuessInput.Ready.casesOn`](../frontier/GuessInput.lean#L177-L194) | §23 |
| [`Flat.GuessInput.Ready.rec`](../frontier/GuessInput.lean#L177-L194) | §23 |
| [`Flat.GuessInput.Ready.recOn`](../frontier/GuessInput.lean#L177-L194) | §23 |
| [`Flat.GuessInput.Ready.trace`](../frontier/GuessInput.lean#L179) | §23 |
| [`Flat.GuessInput.Ready.run`](../frontier/GuessInput.lean#L180) | §23 |
| [`Flat.GuessInput.Ready.held`](../frontier/GuessInput.lean#L183) | §23 |
| [`Flat.GuessInput.Ready.frame`](../frontier/GuessInput.lean#L184) | §23 |
| [`Flat.GuessInput.Ready.words`](../frontier/GuessInput.lean#L185) | §23 |
| [`Flat.GuessInput.Ready.zero`](../frontier/GuessInput.lean#L186) | §23 |
| [`Flat.GuessInput.Ready.fits`](../frontier/GuessInput.lean#L187) | §23 |
| [`Flat.GuessInput.Ready.nodup`](../frontier/GuessInput.lean#L188) | §23 |
| [`Flat.GuessInput.Ready.input`](../frontier/GuessInput.lean#L189) | §23 |
| [`Flat.GuessInput.Ready.cost`](../frontier/GuessInput.lean#L190) | §23 |
| [`Flat.GuessInput.Ready.keys_nodup`](../frontier/GuessInput.lean#L191) | §23 |
| [`Flat.GuessInput.Ready.diagonal`](../frontier/GuessInput.lean#L192) | §23 |
| [`Flat.GuessInput.Ready.bounded`](../frontier/GuessInput.lean#L193) | §23 |
| [`Flat.GuessInput.from_diagonal`](../frontier/GuessInput.lean#L196-L230) · [statement](../frontier/GuessInput.lean#L196-L200) · [proof](../frontier/GuessInput.lean#L201-L230) | [guessinput L13](guessinput.tex#L13), [guessinput L27](guessinput.tex#L27) |
| [`Flat.GuessInput.setup`](../frontier/GuessInput.lean#L232-L237) · [statement](../frontier/GuessInput.lean#L232-L236) · [proof](../frontier/GuessInput.lean#L237) | [guessinput L13](guessinput.tex#L13), [guessinput L27](guessinput.tex#L27) |
| [`Flat.GuessInput.Ready.graph`](../frontier/GuessInput.lean#L239-L241) · [statement](../frontier/GuessInput.lean#L239-L240) · [proof](../frontier/GuessInput.lean#L241) | §23 |

### [SubsetLoop](../frontier/SubsetLoop.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SubsetLoop.program`](../frontier/SubsetLoop.lean#L16-L20) | [subsetloop L3](subsetloop.tex#L3) |
| [`Flat.SubsetLoop.fixed`](../frontier/SubsetLoop.lean#L22-L25) · [statement](../frontier/SubsetLoop.lean#L22) · [proof](../frontier/SubsetLoop.lean#L23-L25) | §23 |
| [`Flat.SubsetLoop.regs`](../frontier/SubsetLoop.lean#L27) | §23 |
| [`Flat.SubsetLoop.atPC`](../frontier/SubsetLoop.lean#L28) | §23 |
| [`Flat.SubsetLoop.set4`](../frontier/SubsetLoop.lean#L32-L36) (private) · [statement](../frontier/SubsetLoop.lean#L32-L33) · [proof](../frontier/SubsetLoop.lean#L34-L36) | §23 |
| [`Flat.SubsetLoop.set5`](../frontier/SubsetLoop.lean#L38-L42) (private) · [statement](../frontier/SubsetLoop.lean#L38-L39) · [proof](../frontier/SubsetLoop.lean#L40-L42) | §23 |
| [`Flat.SubsetLoop.set6`](../frontier/SubsetLoop.lean#L44-L48) (private) · [statement](../frontier/SubsetLoop.lean#L44-L45) · [proof](../frontier/SubsetLoop.lean#L46-L48) | §23 |
| [`Flat.SubsetLoop.reset`](../frontier/SubsetLoop.lean#L50-L54) · [statement](../frontier/SubsetLoop.lean#L50-L51) · [proof](../frontier/SubsetLoop.lean#L52-L54) | §23 |
| [`Flat.SubsetLoop.scan`](../frontier/SubsetLoop.lean#L56-L77) (private) · [statement](../frontier/SubsetLoop.lean#L56-L57) · [proof](../frontier/SubsetLoop.lean#L58-L77) | §23 |
| [`Flat.SubsetLoop.up`](../frontier/SubsetLoop.lean#L79-L90) · [statement](../frontier/SubsetLoop.lean#L79-L81) · [proof](../frontier/SubsetLoop.lean#L82-L90) | [interleave L56](interleave.tex#L56), [subsetloop L25](subsetloop.tex#L25) |
| [`Flat.SubsetLoop.down`](../frontier/SubsetLoop.lean#L92-L104) · [statement](../frontier/SubsetLoop.lean#L92-L94) · [proof](../frontier/SubsetLoop.lean#L95-L104) | [interleave L63](interleave.tex#L63), [subsetloop L25](subsetloop.tex#L25) |
| [`Flat.SubsetLoop.Walk`](../frontier/SubsetLoop.lean#L109-L120) | [subsetloop L3](subsetloop.tex#L3) |
| [`Flat.SubsetLoop.Walk.casesOn`](../frontier/SubsetLoop.lean#L109-L120) | §23 |
| [`Flat.SubsetLoop.Walk.rec`](../frontier/SubsetLoop.lean#L109-L120) | §23 |
| [`Flat.SubsetLoop.Walk.recOn`](../frontier/SubsetLoop.lean#L109-L120) | §23 |
| [`Flat.SubsetLoop.Walk.visit`](../frontier/SubsetLoop.lean#L111-L112) | §23 |
| [`Flat.SubsetLoop.Walk.raise`](../frontier/SubsetLoop.lean#L113-L115) | §23 |
| [`Flat.SubsetLoop.Walk.lower`](../frontier/SubsetLoop.lean#L116-L118) | §23 |
| [`Flat.SubsetLoop.Walk.seq`](../frontier/SubsetLoop.lean#L119-L120) | §23 |
| [`Flat.SubsetLoop.Walk.runs`](../frontier/SubsetLoop.lean#L122-L128) · [statement](../frontier/SubsetLoop.lean#L122-L123) · [proof](../frontier/SubsetLoop.lean#L124-L128) | [subsetloop L35](subsetloop.tex#L35) |
| [`Flat.SubsetLoop.time`](../frontier/SubsetLoop.lean#L130-L132) | §23 |
| [`Flat.SubsetLoop.exact_time`](../frontier/SubsetLoop.lean#L134-L137) · [statement](../frontier/SubsetLoop.lean#L134) · [proof](../frontier/SubsetLoop.lean#L135-L137) | §23 |
| [`Flat.SubsetLoop.loop`](../frontier/SubsetLoop.lean#L141-L187) · [statement](../frontier/SubsetLoop.lean#L141-L146) · [proof](../frontier/SubsetLoop.lean#L147-L187) | [subsetloop L35](subsetloop.tex#L35) |
| [`Flat.SubsetLoop.entry`](../frontier/SubsetLoop.lean#L189) | §23 |
| [`Flat.SubsetLoop.cost`](../frontier/SubsetLoop.lean#L191) | §23 |
| [`Flat.SubsetLoop.cost_eq`](../frontier/SubsetLoop.lean#L193) · [statement](../frontier/SubsetLoop.lean#L193) · [proof](../frontier/SubsetLoop.lean#L193) | [interleave L73](interleave.tex#L73), [subsetloop L11](subsetloop.tex#L11), [subsetloop L20](subsetloop.tex#L20) |
| [`Flat.SubsetLoop.bounded`](../frontier/SubsetLoop.lean#L195-L202) · [statement](../frontier/SubsetLoop.lean#L195-L197) · [proof](../frontier/SubsetLoop.lean#L198-L202) | [subsetloop L11](subsetloop.tex#L11), [subsetloop L20](subsetloop.tex#L20) |
| [`Flat.SubsetLoop.Enumeration.mk`](../frontier/SubsetLoop.lean#L204) | §23 |
| [`Flat.SubsetLoop.Enumeration`](../frontier/SubsetLoop.lean#L204-L209) | §23 |
| [`Flat.SubsetLoop.Enumeration.casesOn`](../frontier/SubsetLoop.lean#L204-L209) | §23 |
| [`Flat.SubsetLoop.Enumeration.rec`](../frontier/SubsetLoop.lean#L204-L209) | §23 |
| [`Flat.SubsetLoop.Enumeration.recOn`](../frontier/SubsetLoop.lean#L204-L209) | §23 |
| [`Flat.SubsetLoop.Enumeration.trace`](../frontier/SubsetLoop.lean#L205) | §23 |
| [`Flat.SubsetLoop.Enumeration.done`](../frontier/SubsetLoop.lean#L207) | §23 |
| [`Flat.SubsetLoop.Enumeration.halt`](../frontier/SubsetLoop.lean#L209) | §23 |
| [`Flat.SubsetLoop.enumerate`](../frontier/SubsetLoop.lean#L211-L224) · [statement](../frontier/SubsetLoop.lean#L211-L213) · [proof](../frontier/SubsetLoop.lean#L214-L224) | [subsetloop L11](subsetloop.tex#L11), [subsetloop L20](subsetloop.tex#L20) |
| [`Flat.SubsetLoop.body`](../frontier/SubsetLoop.lean#L227-L229) | §23 |
| [`Flat.SubsetLoop.body_append`](../frontier/SubsetLoop.lean#L232-L238) · [statement](../frontier/SubsetLoop.lean#L232-L235) · [proof](../frontier/SubsetLoop.lean#L236-L238) | §23 |
| [`Flat.SubsetLoop.body_pos`](../frontier/SubsetLoop.lean#L241-L250) · [statement](../frontier/SubsetLoop.lean#L241-L242) · [proof](../frontier/SubsetLoop.lean#L243-L250) | [guesses L47](guesses.tex#L47) |
| [`Flat.SubsetLoop.body_le`](../frontier/SubsetLoop.lean#L254-L265) · [statement](../frontier/SubsetLoop.lean#L254-L256) · [proof](../frontier/SubsetLoop.lean#L257-L265) | [guesses L47](guesses.tex#L47) |
| [`Flat.SubsetLoop.accumulate`](../frontier/SubsetLoop.lean#L267-L277) · [statement](../frontier/SubsetLoop.lean#L267-L270) · [proof](../frontier/SubsetLoop.lean#L271-L277) | [guesses L33](guesses.tex#L33), [guesses L40](guesses.tex#L40) |

### [Interleave](../frontier/Interleave.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Interleave.Trace`](../frontier/Interleave.lean#L25-L46) | [interleave L3](interleave.tex#L3) |
| [`Flat.Interleave.Trace.casesOn`](../frontier/Interleave.lean#L25-L46) | §23 |
| [`Flat.Interleave.Trace.rec`](../frontier/Interleave.lean#L25-L46) | §23 |
| [`Flat.Interleave.Trace.recOn`](../frontier/Interleave.lean#L25-L46) | §23 |
| [`Flat.Interleave.Trace.visit`](../frontier/Interleave.lean#L28-L32) | §23 |
| [`Flat.Interleave.Trace.raise`](../frontier/Interleave.lean#L33-L37) | §23 |
| [`Flat.Interleave.Trace.lower`](../frontier/Interleave.lean#L38-L42) | §23 |
| [`Flat.Interleave.Trace.seq`](../frontier/Interleave.lean#L43-L46) | §23 |
| [`Flat.Interleave.Trace.fold`](../frontier/Interleave.lean#L48-L52) · [statement](../frontier/Interleave.lean#L48-L49) · [proof](../frontier/Interleave.lean#L50-L52) | §23 |
| [`Flat.Interleave.Trace.bounded`](../frontier/Interleave.lean#L56-L63) · [statement](../frontier/Interleave.lean#L56-L59) · [proof](../frontier/Interleave.lean#L60-L63) | [interleave L76](interleave.tex#L76) |
| [`Flat.Interleave.Complete.mk`](../frontier/Interleave.lean#L68) | §23 |
| [`Flat.Interleave.Complete`](../frontier/Interleave.lean#L68-L76) | [interleave L3](interleave.tex#L3) |
| [`Flat.Interleave.Complete.casesOn`](../frontier/Interleave.lean#L68-L76) | §23 |
| [`Flat.Interleave.Complete.rec`](../frontier/Interleave.lean#L68-L76) | §23 |
| [`Flat.Interleave.Complete.recOn`](../frontier/Interleave.lean#L68-L76) | §23 |
| [`Flat.Interleave.Complete.trace`](../frontier/Interleave.lean#L70) | §23 |
| [`Flat.Interleave.Complete.finish`](../frontier/Interleave.lean#L78-L82) · [statement](../frontier/Interleave.lean#L78-L80) · [proof](../frontier/Interleave.lean#L81-L82) | [interleave L22](interleave.tex#L22), [interleave L41](interleave.tex#L41) |
| [`Flat.Interleave.loop`](../frontier/Interleave.lean#L87-L153) · [statement](../frontier/Interleave.lean#L87-L100) · [proof](../frontier/Interleave.lean#L101-L153) | §23 |
| [`Flat.Interleave.execute`](../frontier/Interleave.lean#L155-L171) · [statement](../frontier/Interleave.lean#L155-L163) · [proof](../frontier/Interleave.lean#L164-L171) | [interleave L22](interleave.tex#L22), [interleave L41](interleave.tex#L41) |

### [GuessGuard](../frontier/GuessGuard.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.GuessGuard.program`](../frontier/GuessGuard.lean#L21-L29) | [guessguard L3](guessguard.tex#L3) |
| [`Flat.GuessGuard.fixed`](../frontier/GuessGuard.lean#L31-L34) · [statement](../frontier/GuessGuard.lean#L31) · [proof](../frontier/GuessGuard.lean#L32-L34) | [guessguard L8](guessguard.tex#L8) |
| [`Flat.GuessGuard.Bank.mk`](../frontier/GuessGuard.lean#L36) | §23 |
| [`Flat.GuessGuard.Bank.mk.noConfusion`](../frontier/GuessGuard.lean#L36) | §23 |
| [`Flat.GuessGuard.Bank`](../frontier/GuessGuard.lean#L36-L49) | §23 |
| [`Flat.GuessGuard.Bank.casesOn`](../frontier/GuessGuard.lean#L36-L49) | §23 |
| [`Flat.GuessGuard.Bank.noConfusion`](../frontier/GuessGuard.lean#L36-L49) | §23 |
| [`Flat.GuessGuard.Bank.rec`](../frontier/GuessGuard.lean#L36-L49) | §23 |
| [`Flat.GuessGuard.Bank.recOn`](../frontier/GuessGuard.lean#L36-L49) | §23 |
| [`Flat.GuessGuard.Bank.mem`](../frontier/GuessGuard.lean#L37) | §23 |
| [`Flat.GuessGuard.Bank.i`](../frontier/GuessGuard.lean#L38) | §23 |
| [`Flat.GuessGuard.Bank.e`](../frontier/GuessGuard.lean#L39) | §23 |
| [`Flat.GuessGuard.Bank.g`](../frontier/GuessGuard.lean#L40) | §23 |
| [`Flat.GuessGuard.Bank.out`](../frontier/GuessGuard.lean#L41) | §23 |
| [`Flat.GuessGuard.Bank.j`](../frontier/GuessGuard.lean#L42) | §23 |
| [`Flat.GuessGuard.Bank.count`](../frontier/GuessGuard.lean#L43) | §23 |
| [`Flat.GuessGuard.Bank.rest`](../frontier/GuessGuard.lean#L44) | §23 |
| [`Flat.GuessGuard.Bank.bad`](../frontier/GuessGuard.lean#L45) | §23 |
| [`Flat.GuessGuard.Bank.key`](../frontier/GuessGuard.lean#L46) | §23 |
| [`Flat.GuessGuard.Bank.a`](../frontier/GuessGuard.lean#L47) | §23 |
| [`Flat.GuessGuard.Bank.b`](../frontier/GuessGuard.lean#L48) | §23 |
| [`Flat.GuessGuard.Bank.tmp`](../frontier/GuessGuard.lean#L49) | §23 |
| [`Flat.GuessGuard.Bank.data`](../frontier/GuessGuard.lean#L51-L52) | §23 |
| [`Flat.GuessGuard.Bank.put`](../frontier/GuessGuard.lean#L54-L64) (private) | §23 |
| [`Flat.GuessGuard.Bank.set`](../frontier/GuessGuard.lean#L66-L72) (private) · [statement](../frontier/GuessGuard.lean#L66-L68) · [proof](../frontier/GuessGuard.lean#L69-L72) | §23 |
| [`Flat.GuessGuard.Run`](../frontier/GuessGuard.lean#L74-L75) | §23 |
| [`Flat.GuessGuard.test`](../frontier/GuessGuard.lean#L79-L83) (private) · [statement](../frontier/GuessGuard.lean#L79-L80) · [proof](../frontier/GuessGuard.lean#L81-L83) | §23 |
| [`Flat.GuessGuard.skip`](../frontier/GuessGuard.lean#L85-L89) (private) · [statement](../frontier/GuessGuard.lean#L85-L86) · [proof](../frontier/GuessGuard.lean#L87-L89) | §23 |
| [`Flat.GuessGuard.load`](../frontier/GuessGuard.lean#L91-L96) (private) · [statement](../frontier/GuessGuard.lean#L91-L93) · [proof](../frontier/GuessGuard.lean#L94-L96) | §23 |
| [`Flat.GuessGuard.alu`](../frontier/GuessGuard.lean#L98-L104) (private) · [statement](../frontier/GuessGuard.lean#L98-L102) · [proof](../frontier/GuessGuard.lean#L103-L104) | §23 |
| [`Flat.GuessGuard.save`](../frontier/GuessGuard.lean#L106-L111) (private) · [statement](../frontier/GuessGuard.lean#L106-L109) · [proof](../frontier/GuessGuard.lean#L110-L111) | §23 |
| [`Flat.GuessGuard.subtract`](../frontier/GuessGuard.lean#L113-L115) (private) · [statement](../frontier/GuessGuard.lean#L113-L114) · [proof](../frontier/GuessGuard.lean#L115) | §23 |
| [`Flat.GuessGuard.bit_le`](../frontier/GuessGuard.lean#L117) (private) · [statement](../frontier/GuessGuard.lean#L117) · [proof](../frontier/GuessGuard.lean#L117) | §23 |
| [`Flat.GuessGuard.record`](../frontier/GuessGuard.lean#L121-L145) (private) · [statement](../frontier/GuessGuard.lean#L121-L127) · [proof](../frontier/GuessGuard.lean#L128-L145) | §23 |
| [`Flat.GuessGuard.flag`](../frontier/GuessGuard.lean#L149) | §23 |
| [`Flat.GuessGuard.finish`](../frontier/GuessGuard.lean#L151-L173) (private) · [statement](../frontier/GuessGuard.lean#L151-L152) · [proof](../frontier/GuessGuard.lean#L153-L173) | §23 |
| [`Flat.GuessGuard.count_cons`](../frontier/GuessGuard.lean#L177-L179) (private) · [statement](../frontier/GuessGuard.lean#L177-L178) · [proof](../frontier/GuessGuard.lean#L179) | §23 |
| [`Flat.GuessGuard.scan`](../frontier/GuessGuard.lean#L181-L236) (private) · [statement](../frontier/GuessGuard.lean#L181-L192) · [proof](../frontier/GuessGuard.lean#L193-L236) | §23 |
| [`Flat.GuessGuard.entry`](../frontier/GuessGuard.lean#L238-L239) | [guessguard L3](guessguard.tex#L3) |
| [`Flat.GuessGuard.status`](../frontier/GuessGuard.lean#L241-L242) | §23 |
| [`Flat.GuessGuard.ram`](../frontier/GuessGuard.lean#L244) | §23 |
| [`Flat.GuessGuard.room`](../frontier/GuessGuard.lean#L246-L251) (private) · [statement](../frontier/GuessGuard.lean#L246) · [proof](../frontier/GuessGuard.lean#L247-L251) | §23 |
| [`Flat.GuessGuard.bounded`](../frontier/GuessGuard.lean#L253-L262) · [statement](../frontier/GuessGuard.lean#L253-L256) · [proof](../frontier/GuessGuard.lean#L257-L262) | [guessguard L42](guessguard.tex#L42) |
| [`Flat.GuessGuard.Prepared.mk`](../frontier/GuessGuard.lean#L264) | §23 |
| [`Flat.GuessGuard.Prepared`](../frontier/GuessGuard.lean#L264-L271) | §23 |
| [`Flat.GuessGuard.Prepared.casesOn`](../frontier/GuessGuard.lean#L264-L271) | §23 |
| [`Flat.GuessGuard.Prepared.rec`](../frontier/GuessGuard.lean#L264-L271) | §23 |
| [`Flat.GuessGuard.Prepared.recOn`](../frontier/GuessGuard.lean#L264-L271) | §23 |
| [`Flat.GuessGuard.Prepared.out`](../frontier/GuessGuard.lean#L266) | §23 |
| [`Flat.GuessGuard.Prepared.untouched`](../frontier/GuessGuard.lean#L267) | §23 |
| [`Flat.GuessGuard.Prepared.fits`](../frontier/GuessGuard.lean#L268) | §23 |
| [`Flat.GuessGuard.Prepared.trace`](../frontier/GuessGuard.lean#L269) | §23 |
| [`Flat.GuessGuard.prepare`](../frontier/GuessGuard.lean#L273-L286) · [statement](../frontier/GuessGuard.lean#L273-L277) · [proof](../frontier/GuessGuard.lean#L278-L286) | [guessguard L18](guessguard.tex#L18), [guessguard L27](guessguard.tex#L27) |
| [`Flat.GuessGuard.Prepared.frame`](../frontier/GuessGuard.lean#L288-L290) · [statement](../frontier/GuessGuard.lean#L288-L289) · [proof](../frontier/GuessGuard.lean#L290) | §23 |
| [`Flat.GuessGuard.Prepared.halt`](../frontier/GuessGuard.lean#L292-L301) · [statement](../frontier/GuessGuard.lean#L292-L294) · [proof](../frontier/GuessGuard.lean#L295-L301) | [guessguard L18](guessguard.tex#L18), [guessguard L27](guessguard.tex#L27) |
| [`Flat.GuessGuard.stored`](../frontier/GuessGuard.lean#L304-L305) | §23 |
| [`Flat.GuessGuard.Prepared.stored_eq`](../frontier/GuessGuard.lean#L307-L311) · [statement](../frontier/GuessGuard.lean#L307-L308) · [proof](../frontier/GuessGuard.lean#L309-L311) | §23 |
| [`Flat.GuessGuard.inclusion`](../frontier/GuessGuard.lean#L315-L318) · [statement](../frontier/GuessGuard.lean#L315-L316) · [proof](../frontier/GuessGuard.lean#L317-L318) | §23 |
| [`Flat.GuessGuard.classify`](../frontier/GuessGuard.lean#L320-L325) · [statement](../frontier/GuessGuard.lean#L320-L323) · [proof](../frontier/GuessGuard.lean#L324-L325) | [guessguard L49](guessguard.tex#L49) |
| [`Flat.GuessGuard.combine`](../frontier/GuessGuard.lean#L329-L333) | §23 |
| [`Flat.GuessGuard.resume`](../frontier/GuessGuard.lean#L335-L342) | [guessguard L67](guessguard.tex#L67) |
| [`Flat.GuessGuard.residual`](../frontier/GuessGuard.lean#L344-L345) | §23 |
| [`Flat.GuessGuard.charge`](../frontier/GuessGuard.lean#L347-L348) | §23 |
| [`Flat.GuessGuard.agreement`](../frontier/GuessGuard.lean#L350-L372) · [statement](../frontier/GuessGuard.lean#L350-L354) · [proof](../frontier/GuessGuard.lean#L355-L372) | [guessguard L76](guessguard.tex#L76) |
| [`Flat.GuessGuard.charge_le`](../frontier/GuessGuard.lean#L374-L377) · [statement](../frontier/GuessGuard.lean#L374-L375) · [proof](../frontier/GuessGuard.lean#L376-L377) | [guessguard L53](guessguard.tex#L53), [guessguard L61](guessguard.tex#L61) |
| [`Flat.GuessGuard.Prepared.tryGuess`](../frontier/GuessGuard.lean#L380-L399) · [statement](../frontier/GuessGuard.lean#L380-L390) · [proof](../frontier/GuessGuard.lean#L391-L399) | [guessguard L53](guessguard.tex#L53), [guessguard L61](guessguard.tex#L61) |

### [Guesses](../frontier/Guesses.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Guesses.fee`](../frontier/Guesses.lean#L19-L22) | §23 |
| [`Flat.Guesses.bill`](../frontier/Guesses.lean#L24-L28) | §23 |
| [`Flat.Guesses.bill_le`](../frontier/Guesses.lean#L30-L39) · [statement](../frontier/Guesses.lean#L30-L31) · [proof](../frontier/Guesses.lean#L32-L39) | [guesses L33](guesses.tex#L33), [guesses L40](guesses.tex#L40) |
| [`Flat.Guesses.charge`](../frontier/Guesses.lean#L41-L44) | §23 |
| [`Flat.Guesses.first`](../frontier/Guesses.lean#L46-L47) | §23 |
| [`Flat.Guesses.first_eq`](../frontier/Guesses.lean#L49-L51) · [statement](../frontier/Guesses.lean#L49-L50) · [proof](../frontier/Guesses.lean#L51) | [guesses L12](guesses.tex#L12), [guesses L19](guesses.tex#L19) |
| [`Flat.Guesses.charge_le`](../frontier/Guesses.lean#L53-L68) · [statement](../frontier/Guesses.lean#L53-L54) · [proof](../frontier/Guesses.lean#L55-L68) | [guesses L33](guesses.tex#L33), [guesses L40](guesses.tex#L40) |
| [`Flat.Guesses.Call`](../frontier/Guesses.lean#L71-L75) | [guesses L3](guesses.tex#L3) |
| [`Flat.Guesses.Call.test`](../frontier/Guesses.lean#L79-L88) · [statement](../frontier/Guesses.lean#L79-L85) · [proof](../frontier/Guesses.lean#L86-L88) | [guesses L12](guesses.tex#L12), [guesses L19](guesses.tex#L19) |
| [`Flat.Guesses.Safe.mk`](../frontier/Guesses.lean#L90) | §23 |
| [`Flat.Guesses.Safe`](../frontier/Guesses.lean#L90-L94) | [guesses L22](guesses.tex#L22) |
| [`Flat.Guesses.Safe.casesOn`](../frontier/Guesses.lean#L90-L94) | §23 |
| [`Flat.Guesses.Safe.rec`](../frontier/Guesses.lean#L90-L94) | §23 |
| [`Flat.Guesses.Safe.recOn`](../frontier/Guesses.lean#L90-L94) | §23 |
| [`Flat.Guesses.Safe.diagonal`](../frontier/Guesses.lean#L92) | §23 |
| [`Flat.Guesses.Safe.bank`](../frontier/Guesses.lean#L93) | §23 |
| [`Flat.Guesses.Safe.words`](../frontier/Guesses.lean#L94) | §23 |
| [`Flat.Guesses.Safe.frame`](../frontier/Guesses.lean#L97-L101) · [statement](../frontier/Guesses.lean#L97-L99) · [proof](../frontier/Guesses.lean#L100-L101) | §23 |
| [`Flat.Guesses.Safe.change`](../frontier/Guesses.lean#L104-L115) · [statement](../frontier/Guesses.lean#L104-L106) · [proof](../frontier/Guesses.lean#L107-L115) | §23 |
| [`Flat.Guesses.Resume`](../frontier/Guesses.lean#L117-L124) | [guesses L3](guesses.tex#L3) |
| [`Flat.Guesses.execute`](../frontier/Guesses.lean#L126-L155) · [statement](../frontier/Guesses.lean#L126-L131) · [proof](../frontier/Guesses.lean#L132-L155) | [guesses L12](guesses.tex#L12), [guesses L19](guesses.tex#L19) |

### [SccBase](../frontier/SccBase.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SccBase.Row`](../frontier/SccBase.lean#L9-L11) | [sccrows L10](sccrows.tex#L10) |
| [`Flat.SccBase.tables`](../frontier/SccBase.lean#L15-L16) | [pivotscan L10](pivotscan.tex#L10), [sccrows L10](sccrows.tex#L10) |
| [`Flat.SccBase.rank`](../frontier/SccBase.lean#L18-L19) | [pivotscan L10](pivotscan.tex#L10) |

### [SccStore](../frontier/SccStore.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SccStore.tags`](../frontier/SccStore.lean#L18) | §23 |
| [`Flat.SccStore.bottom`](../frontier/SccStore.lean#L19) | §23 |
| [`Flat.SccStore.top`](../frontier/SccStore.lean#L20) | §23 |
| [`Flat.SccStore.vector`](../frontier/SccStore.lean#L21) | §23 |
| [`Flat.SccStore.length_vector`](../frontier/SccStore.lean#L22-L23) · [statement](../frontier/SccStore.lean#L22-L23) · [proof](../frontier/SccStore.lean#L23) | §23 |
| [`Flat.SccStore.cons_vec`](../frontier/SccStore.lean#L25-L26) · [statement](../frontier/SccStore.lean#L25-L26) · [proof](../frontier/SccStore.lean#L26) | §23 |
| [`Flat.SccStore.Space.mk`](../frontier/SccStore.lean#L30) | §23 |
| [`Flat.SccStore.Space`](../frontier/SccStore.lean#L30-L37) | [sccpass L16](sccpass.tex#L16), [sccsim L3](sccsim.tex#L3) |
| [`Flat.SccStore.Space.casesOn`](../frontier/SccStore.lean#L30-L37) | §23 |
| [`Flat.SccStore.Space.rec`](../frontier/SccStore.lean#L30-L37) | §23 |
| [`Flat.SccStore.Space.recOn`](../frontier/SccStore.lean#L30-L37) | §23 |
| [`Flat.SccStore.Space.pos`](../frontier/SccStore.lean#L31) | §23 |
| [`Flat.SccStore.Space.hlo`](../frontier/SccStore.lean#L32) | §23 |
| [`Flat.SccStore.Space.hhi`](../frontier/SccStore.lean#L33) | §23 |
| [`Flat.SccStore.Space.room`](../frontier/SccStore.lean#L34) | §23 |
| [`Flat.SccStore.Space.roots`](../frontier/SccStore.lean#L35) | §23 |
| [`Flat.SccStore.Space.sep`](../frontier/SccStore.lean#L36) | §23 |
| [`Flat.SccStore.Space.endSpace`](../frontier/SccStore.lean#L37) | §23 |
| [`Flat.SccStore.Table`](../frontier/SccStore.lean#L39-L40) | §23 |
| [`Flat.SccStore.Frames`](../frontier/SccStore.lean#L42-L46) | [sccsim L17](sccsim.tex#L17) |
| [`Flat.SccStore.row_frame`](../frontier/SccStore.lean#L48-L56) · [statement](../frontier/SccStore.lean#L48-L49) · [proof](../frontier/SccStore.lean#L50-L56) | [sccsim L65](sccsim.tex#L65) |
| [`Flat.SccStore.frames_frame`](../frontier/SccStore.lean#L58-L70) · [statement](../frontier/SccStore.lean#L58-L59) · [proof](../frontier/SccStore.lean#L60-L70) | [sccsim L66](sccsim.tex#L66) |
| [`Flat.SccStore.Tagged`](../frontier/SccStore.lean#L74-L75) | [sccsim L17](sccsim.tex#L17) |
| [`Flat.SccStore.Live.mk`](../frontier/SccStore.lean#L77) | §23 |
| [`Flat.SccStore.Live`](../frontier/SccStore.lean#L77-L84) | [sccsim L17](sccsim.tex#L17) |
| [`Flat.SccStore.Live.casesOn`](../frontier/SccStore.lean#L77-L84) | §23 |
| [`Flat.SccStore.Live.rec`](../frontier/SccStore.lean#L77-L84) | §23 |
| [`Flat.SccStore.Live.recOn`](../frontier/SccStore.lean#L77-L84) | §23 |
| [`Flat.SccStore.Live.table`](../frontier/SccStore.lean#L79) | §23 |
| [`Flat.SccStore.Live.roots`](../frontier/SccStore.lean#L80) | §23 |
| [`Flat.SccStore.Live.output`](../frontier/SccStore.lean#L81) | §23 |
| [`Flat.SccStore.Live.marks`](../frontier/SccStore.lean#L82) | §23 |
| [`Flat.SccStore.Live.stack`](../frontier/SccStore.lean#L83) | §23 |
| [`Flat.SccStore.Live.number`](../frontier/SccStore.lean#L84) | §23 |
| [`Flat.SccStore.Space.table`](../frontier/SccStore.lean#L86-L94) · [statement](../frontier/SccStore.lean#L86-L88) · [proof](../frontier/SccStore.lean#L89-L94) | §23 |
| [`Flat.SccStore.Space.input`](../frontier/SccStore.lean#L96-L106) · [statement](../frontier/SccStore.lean#L96-L99) · [proof](../frontier/SccStore.lean#L100-L106) | §23 |
| [`Flat.SccStore.Space.result`](../frontier/SccStore.lean#L108-L112) · [statement](../frontier/SccStore.lean#L108-L111) · [proof](../frontier/SccStore.lean#L112) | §23 |
| [`Flat.SccStore.pair_frame`](../frontier/SccStore.lean#L114-L117) · [statement](../frontier/SccStore.lean#L114-L115) · [proof](../frontier/SccStore.lean#L116-L117) | §23 |
| [`Flat.SccStore.update_frame`](../frontier/SccStore.lean#L119-L121) · [statement](../frontier/SccStore.lean#L119-L120) · [proof](../frontier/SccStore.lean#L121) | §23 |
| [`Flat.SccStore.Word_update`](../frontier/SccStore.lean#L123-L129) · [statement](../frontier/SccStore.lean#L123-L124) · [proof](../frontier/SccStore.lean#L125-L129) | §23 |
| [`Flat.SccStore.pushed`](../frontier/SccStore.lean#L131-L133) | §23 |
| [`Flat.SccStore.push_frame`](../frontier/SccStore.lean#L135-L143) · [statement](../frontier/SccStore.lean#L135-L137) · [proof](../frontier/SccStore.lean#L138-L143) | §23 |

### [SccUpdate](../frontier/SccUpdate.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SccStore.Live.root`](../frontier/SccUpdate.lean#L13-L22) · [statement](../frontier/SccUpdate.lean#L13-L16) · [proof](../frontier/SccUpdate.lean#L17-L22) | [sccsim L85](sccsim.tex#L85) |
| [`Flat.SccStore.Live.arc`](../frontier/SccUpdate.lean#L24-L52) · [statement](../frontier/SccUpdate.lean#L24-L32) · [proof](../frontier/SccUpdate.lean#L33-L52) | [sccsim L94](sccsim.tex#L94) |
| [`Flat.SccStore.popped`](../frontier/SccUpdate.lean#L54) | §23 |
| [`Flat.SccStore.Live.pop`](../frontier/SccUpdate.lean#L56-L90) · [statement](../frontier/SccUpdate.lean#L56-L62) · [proof](../frontier/SccUpdate.lean#L63-L90) | [sccsim L101](sccsim.tex#L101) |
| [`Flat.SccStore.Live.push`](../frontier/SccUpdate.lean#L94-L133) · [statement](../frontier/SccUpdate.lean#L94-L101) · [proof](../frontier/SccUpdate.lean#L102-L133) | [sccsim L77](sccsim.tex#L77) |

### [SccStep](../frontier/SccStep.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SccStep.program`](../frontier/SccStep.lean#L18-L38) | [sccstep L3](sccstep.tex#L3) |
| [`Flat.SccStep.fixed`](../frontier/SccStep.lean#L40-L43) · [statement](../frontier/SccStep.lean#L40) · [proof](../frontier/SccStep.lean#L41-L43) | [sccstep L10](sccstep.tex#L10) |
| [`Flat.SccStep.Bank.mk`](../frontier/SccStep.lean#L45) | §23 |
| [`Flat.SccStep.Bank.mk.noConfusion`](../frontier/SccStep.lean#L45) | §23 |
| [`Flat.SccStep.Bank`](../frontier/SccStep.lean#L45-L55) | [sccstep L3](sccstep.tex#L3) |
| [`Flat.SccStep.Bank.casesOn`](../frontier/SccStep.lean#L45-L55) | §23 |
| [`Flat.SccStep.Bank.noConfusion`](../frontier/SccStep.lean#L45-L55) | §23 |
| [`Flat.SccStep.Bank.rec`](../frontier/SccStep.lean#L45-L55) | §23 |
| [`Flat.SccStep.Bank.recOn`](../frontier/SccStep.lean#L45-L55) | §23 |
| [`Flat.SccStep.Bank.mem`](../frontier/SccStep.lean#L46) | §23 |
| [`Flat.SccStep.Bank.fuel`](../frontier/SccStep.lean#L47) | §23 |
| [`Flat.SccStep.Bank.head`](../frontier/SccStep.lean#L48) | §23 |
| [`Flat.SccStep.Bank.label`](../frontier/SccStep.lean#L49) | §23 |
| [`Flat.SccStep.Bank.stack`](../frontier/SccStep.lean#L50) | §23 |
| [`Flat.SccStep.Bank.sp`](../frontier/SccStep.lean#L51) | §23 |
| [`Flat.SccStep.Bank.root`](../frontier/SccStep.lean#L52) | §23 |
| [`Flat.SccStep.Bank.endRoot`](../frontier/SccStep.lean#L53) | §23 |
| [`Flat.SccStep.Bank.out`](../frontier/SccStep.lean#L54) | §23 |
| [`Flat.SccStep.Bank.num`](../frontier/SccStep.lean#L55) | §23 |
| [`Flat.SccStep.Bank.data`](../frontier/SccStep.lean#L57-L58) | §23 |
| [`Flat.SccStep.atPC`](../frontier/SccStep.lean#L60) | [sccstep L3](sccstep.tex#L3) |
| [`Flat.SccStep.Bank.dec`](../frontier/SccStep.lean#L62) | §23 |
| [`Flat.SccStep.Bank.nextRoot`](../frontier/SccStep.lean#L64) | §23 |
| [`Flat.SccStep.Bank.nextArc`](../frontier/SccStep.lean#L66-L67) | §23 |
| [`Flat.SccStep.Bank.push`](../frontier/SccStep.lean#L69-L73) | §23 |
| [`Flat.SccStep.Bank.pop`](../frontier/SccStep.lean#L75-L80) | [sccstep L55](sccstep.tex#L55) |
| [`Flat.SccStep.Tick`](../frontier/SccStep.lean#L83-L85) | [sccstep L22](sccstep.tex#L22) |
| [`Flat.SccStep.load`](../frontier/SccStep.lean#L89-L93) (private) · [statement](../frontier/SccStep.lean#L89-L91) · [proof](../frontier/SccStep.lean#L92-L93) | §23 |
| [`Flat.SccStep.calcWord`](../frontier/SccStep.lean#L95-L100) (private) · [statement](../frontier/SccStep.lean#L95-L98) · [proof](../frontier/SccStep.lean#L99-L100) | §23 |
| [`Flat.SccStep.store`](../frontier/SccStep.lean#L102-L105) (private) · [statement](../frontier/SccStep.lean#L102-L104) · [proof](../frontier/SccStep.lean#L105) | §23 |
| [`Flat.SccStep.skip`](../frontier/SccStep.lean#L107-L112) (private) · [statement](../frontier/SccStep.lean#L107-L109) · [proof](../frontier/SccStep.lean#L110-L112) | §23 |
| [`Flat.SccStep.test`](../frontier/SccStep.lean#L114-L119) (private) · [statement](../frontier/SccStep.lean#L114-L116) · [proof](../frontier/SccStep.lean#L117-L119) | §23 |
| [`Flat.SccStep.jump`](../frontier/SccStep.lean#L121-L123) (private) · [statement](../frontier/SccStep.lean#L121-L122) · [proof](../frontier/SccStep.lean#L123) | §23 |
| [`Flat.SccStep.last`](../frontier/SccStep.lean#L125-L128) (private) · [statement](../frontier/SccStep.lean#L125-L126) · [proof](../frontier/SccStep.lean#L127-L128) | §23 |
| [`Flat.SccStep.stop`](../frontier/SccStep.lean#L132-L137) · [statement](../frontier/SccStep.lean#L132-L133) · [proof](../frontier/SccStep.lean#L134-L137) | [sccstep L43](sccstep.tex#L43) |
| [`Flat.SccStep.done`](../frontier/SccStep.lean#L139-L141) · [statement](../frontier/SccStep.lean#L139-L140) · [proof](../frontier/SccStep.lean#L141) | §23 |
| [`Flat.SccStep.halt`](../frontier/SccStep.lean#L143-L145) · [statement](../frontier/SccStep.lean#L143-L144) · [proof](../frontier/SccStep.lean#L145) | [sccstep L32](sccstep.tex#L32), [sccstep L41](sccstep.tex#L41) |
| [`Flat.SccStep.start`](../frontier/SccStep.lean#L147-L153) (private) · [statement](../frontier/SccStep.lean#L147-L148) · [proof](../frontier/SccStep.lean#L149-L153) | §23 |
| [`Flat.SccStep.idle`](../frontier/SccStep.lean#L155-L160) · [statement](../frontier/SccStep.lean#L155-L156) · [proof](../frontier/SccStep.lean#L157-L160) | [sccstep L32](sccstep.tex#L32), [sccstep L41](sccstep.tex#L41) |
| [`Flat.SccStep.pop`](../frontier/SccStep.lean#L162-L184) · [statement](../frontier/SccStep.lean#L162-L164) · [proof](../frontier/SccStep.lean#L165-L184) | [sccstep L32](sccstep.tex#L32), [sccstep L41](sccstep.tex#L41) |
| [`Flat.SccStep.root`](../frontier/SccStep.lean#L186-L198) (private) · [statement](../frontier/SccStep.lean#L186-L189) · [proof](../frontier/SccStep.lean#L190-L198) | [sccstep L74](sccstep.tex#L74) |
| [`Flat.SccStep.arc`](../frontier/SccStep.lean#L200-L217) (private) · [statement](../frontier/SccStep.lean#L200-L204) · [proof](../frontier/SccStep.lean#L205-L217) | [sccstep L77](sccstep.tex#L77) |
| [`Flat.SccStep.seen`](../frontier/SccStep.lean#L219-L227) (private) · [statement](../frontier/SccStep.lean#L219-L220) · [proof](../frontier/SccStep.lean#L221-L227) | [sccstep L87](sccstep.tex#L87) |
| [`Flat.SccStep.fresh`](../frontier/SccStep.lean#L229-L246) (private) · [statement](../frontier/SccStep.lean#L229-L232) · [proof](../frontier/SccStep.lean#L233-L246) | [sccstep L87](sccstep.tex#L87) |
| [`Flat.SccStep.rootSeen`](../frontier/SccStep.lean#L248-L255) · [statement](../frontier/SccStep.lean#L248-L252) · [proof](../frontier/SccStep.lean#L253-L255) | [sccstep L59](sccstep.tex#L59), [sccstep L70](sccstep.tex#L70) |
| [`Flat.SccStep.rootFresh`](../frontier/SccStep.lean#L257-L265) · [statement](../frontier/SccStep.lean#L257-L262) · [proof](../frontier/SccStep.lean#L263-L265) | [sccstep L59](sccstep.tex#L59), [sccstep L70](sccstep.tex#L70) |
| [`Flat.SccStep.arcSeen`](../frontier/SccStep.lean#L267-L274) · [statement](../frontier/SccStep.lean#L267-L271) · [proof](../frontier/SccStep.lean#L272-L274) | [sccstep L64](sccstep.tex#L64) |
| [`Flat.SccStep.arcFresh`](../frontier/SccStep.lean#L276-L284) · [statement](../frontier/SccStep.lean#L276-L281) · [proof](../frontier/SccStep.lean#L282-L284) | [sccstep L64](sccstep.tex#L64) |
| [`Flat.SccStep.Bank.bounded`](../frontier/SccStep.lean#L286-L309) · [statement](../frontier/SccStep.lean#L286-L290) · [proof](../frontier/SccStep.lean#L291-L309) | [sccstep L91](sccstep.tex#L91) |
| [`Flat.SccStep.Tick.words`](../frontier/SccStep.lean#L311-L314) · [statement](../frontier/SccStep.lean#L311-L312) · [proof](../frontier/SccStep.lean#L313-L314) | [sccstep L91](sccstep.tex#L91) |

### [SccSim](../frontier/SccSim.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SccStore.bank`](../frontier/SccSim.lean#L14-L16) | [sccsim L3](sccsim.tex#L3) |
| [`Flat.SccStore.Sim`](../frontier/SccSim.lean#L18-L21) | §23 |
| [`Flat.SccStore.visit`](../frontier/SccSim.lean#L25-L53) (private) · [statement](../frontier/SccSim.lean#L25-L34) · [proof](../frontier/SccSim.lean#L35-L53) | [sccsim L44](sccsim.tex#L44), [sccsim L54](sccsim.tex#L54) |
| [`Flat.SccStore.rootCase`](../frontier/SccSim.lean#L55-L81) (private) · [statement](../frontier/SccSim.lean#L55-L58) · [proof](../frontier/SccSim.lean#L59-L81) | [sccsim L86](sccsim.tex#L86) |
| [`Flat.SccStore.arcCase`](../frontier/SccSim.lean#L83-L112) (private) · [statement](../frontier/SccSim.lean#L83-L86) · [proof](../frontier/SccSim.lean#L87-L112) | [sccsim L95](sccsim.tex#L95) |
| [`Flat.SccStore.popCase`](../frontier/SccSim.lean#L115-L137) (private) · [statement](../frontier/SccSim.lean#L115-L118) · [proof](../frontier/SccSim.lean#L119-L137) | [sccsim L101](sccsim.tex#L101) |
| [`Flat.SccStore.simulate`](../frontier/SccSim.lean#L139-L161) · [statement](../frontier/SccSim.lean#L139-L142) · [proof](../frontier/SccSim.lean#L143-L161) | [sccpass L38](sccpass.tex#L38), [sccsim L44](sccsim.tex#L44), [sccsim L54](sccsim.tex#L54) |

### [SccPass](../frontier/SccPass.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SccPass.cost`](../frontier/SccPass.lean#L19) | §23 |
| [`Flat.SccPass.entry`](../frontier/SccPass.lean#L21-L22) | [sccpass L3](sccpass.tex#L3) |
| [`Flat.SccPass.result`](../frontier/SccPass.lean#L26-L27) | §23 |
| [`Flat.SccPass.Done.mk`](../frontier/SccPass.lean#L29) | §23 |
| [`Flat.SccPass.Done`](../frontier/SccPass.lean#L29-L42) | [sccpass L3](sccpass.tex#L3) |
| [`Flat.SccPass.Done.casesOn`](../frontier/SccPass.lean#L29-L42) | §23 |
| [`Flat.SccPass.Done.rec`](../frontier/SccPass.lean#L29-L42) | §23 |
| [`Flat.SccPass.Done.recOn`](../frontier/SccPass.lean#L29-L42) | §23 |
| [`Flat.SccPass.Done.words`](../frontier/SccPass.lean#L31) | §23 |
| [`Flat.SccPass.Done.frame`](../frontier/SccPass.lean#L32) | §23 |
| [`Flat.SccPass.Done.output`](../frontier/SccPass.lean#L33) | §23 |
| [`Flat.SccPass.Done.marks`](../frontier/SccPass.lean#L35) | §23 |
| [`Flat.SccPass.Done.trace`](../frontier/SccPass.lean#L36) | §23 |
| [`Flat.SccPass.Done.halt`](../frontier/SccPass.lean#L41) | §23 |
| [`Flat.SccPass.initial`](../frontier/SccPass.lean#L45-L56) · [statement](../frontier/SccPass.lean#L45-L46) · [proof](../frontier/SccPass.lean#L47-L56) | [sccpass L13](sccpass.tex#L13), [sccpass L28](sccpass.tex#L28) |
| [`Flat.SccPass.clock`](../frontier/SccPass.lean#L62-L78) · [statement](../frontier/SccPass.lean#L62-L70) · [proof](../frontier/SccPass.lean#L71-L78) | [sccpass L28](sccpass.tex#L28) |
| [`Flat.SccPass.execute`](../frontier/SccPass.lean#L80-L104) · [statement](../frontier/SccPass.lean#L80-L85) · [proof](../frontier/SccPass.lean#L86-L104) | [sccpass L13](sccpass.tex#L13), [sccpass L28](sccpass.tex#L28) |

### [SccRows](../frontier/SccRows.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SccRows.program`](../frontier/SccRows.lean#L20-L37) | §23 |
| [`Flat.SccRows.fixed`](../frontier/SccRows.lean#L39-L42) · [statement](../frontier/SccRows.lean#L39) · [proof](../frontier/SccRows.lean#L40-L42) | [sccrows L23](sccrows.tex#L23), [sccrows L36](sccrows.tex#L36) |
| [`Flat.SccRows.Bank.mk`](../frontier/SccRows.lean#L44) | §23 |
| [`Flat.SccRows.Bank.mk.noConfusion`](../frontier/SccRows.lean#L44) | §23 |
| [`Flat.SccRows.Bank`](../frontier/SccRows.lean#L44-L56) | §23 |
| [`Flat.SccRows.Bank.casesOn`](../frontier/SccRows.lean#L44-L56) | §23 |
| [`Flat.SccRows.Bank.noConfusion`](../frontier/SccRows.lean#L44-L56) | §23 |
| [`Flat.SccRows.Bank.rec`](../frontier/SccRows.lean#L44-L56) | §23 |
| [`Flat.SccRows.Bank.recOn`](../frontier/SccRows.lean#L44-L56) | §23 |
| [`Flat.SccRows.Bank.mem`](../frontier/SccRows.lean#L45) | §23 |
| [`Flat.SccRows.Bank.i`](../frontier/SccRows.lean#L46) | §23 |
| [`Flat.SccRows.Bank.e`](../frontier/SccRows.lean#L47) | §23 |
| [`Flat.SccRows.Bank.z`](../frontier/SccRows.lean#L48) | §23 |
| [`Flat.SccRows.Bank.b`](../frontier/SccRows.lean#L49) | §23 |
| [`Flat.SccRows.Bank.c`](../frontier/SccRows.lean#L50) | §23 |
| [`Flat.SccRows.Bank.f`](../frontier/SccRows.lean#L51) | §23 |
| [`Flat.SccRows.Bank.r`](../frontier/SccRows.lean#L52) | §23 |
| [`Flat.SccRows.Bank.u`](../frontier/SccRows.lean#L53) | §23 |
| [`Flat.SccRows.Bank.v`](../frontier/SccRows.lean#L54) | §23 |
| [`Flat.SccRows.Bank.a`](../frontier/SccRows.lean#L55) | §23 |
| [`Flat.SccRows.Bank.x`](../frontier/SccRows.lean#L56) | §23 |
| [`Flat.SccRows.Bank.data`](../frontier/SccRows.lean#L58-L59) | §23 |
| [`Flat.SccRows.Bank.put`](../frontier/SccRows.lean#L61-L70) (private) | §23 |
| [`Flat.SccRows.Bank.set`](../frontier/SccRows.lean#L72-L77) (private) · [statement](../frontier/SccRows.lean#L72-L73) · [proof](../frontier/SccRows.lean#L74-L77) | §23 |
| [`Flat.SccRows.Run`](../frontier/SccRows.lean#L79-L80) | §23 |
| [`Flat.SccRows.skip`](../frontier/SccRows.lean#L85-L89) (private) · [statement](../frontier/SccRows.lean#L85-L86) · [proof](../frontier/SccRows.lean#L87-L89) | §23 |
| [`Flat.SccRows.test`](../frontier/SccRows.lean#L91-L95) (private) · [statement](../frontier/SccRows.lean#L91-L92) · [proof](../frontier/SccRows.lean#L93-L95) | §23 |
| [`Flat.SccRows.load`](../frontier/SccRows.lean#L97-L102) (private) · [statement](../frontier/SccRows.lean#L97-L99) · [proof](../frontier/SccRows.lean#L100-L102) | §23 |
| [`Flat.SccRows.plus`](../frontier/SccRows.lean#L104-L108) (private) · [statement](../frontier/SccRows.lean#L104-L106) · [proof](../frontier/SccRows.lean#L107-L108) | §23 |
| [`Flat.SccRows.save`](../frontier/SccRows.lean#L110-L115) (private) · [statement](../frontier/SccRows.lean#L110-L113) · [proof](../frontier/SccRows.lean#L114-L115) | §23 |
| [`Flat.SccRows.clearAt`](../frontier/SccRows.lean#L122-L123) | §23 |
| [`Flat.SccRows.push`](../frontier/SccRows.lean#L125-L126) | §23 |
| [`Flat.SccRows.vertex`](../frontier/SccRows.lean#L128-L140) (private) · [statement](../frontier/SccRows.lean#L128-L131) · [proof](../frontier/SccRows.lean#L132-L140) | §23 |
| [`Flat.SccRows.pair`](../frontier/SccRows.lean#L142-L149) (private) · [statement](../frontier/SccRows.lean#L142-L144) · [proof](../frontier/SccRows.lean#L145-L149) | §23 |
| [`Flat.SccRows.linkF`](../frontier/SccRows.lean#L151-L160) (private) · [statement](../frontier/SccRows.lean#L151-L153) · [proof](../frontier/SccRows.lean#L154-L160) | §23 |
| [`Flat.SccRows.linkR`](../frontier/SccRows.lean#L162-L172) (private) · [statement](../frontier/SccRows.lean#L162-L164) · [proof](../frontier/SccRows.lean#L165-L172) | §23 |
| [`Flat.SccRows.moveRow`](../frontier/SccRows.lean#L177-L186) (private) · [statement](../frontier/SccRows.lean#L177-L179) · [proof](../frontier/SccRows.lean#L180-L186) | §23 |
| [`Flat.SccRows.away`](../frontier/SccRows.lean#L188-L191) (private) · [statement](../frontier/SccRows.lean#L188-L189) · [proof](../frontier/SccRows.lean#L190-L191) | §23 |
| [`Flat.SccRows.pushFrame`](../frontier/SccRows.lean#L193-L195) (private) · [statement](../frontier/SccRows.lean#L193-L194) · [proof](../frontier/SccRows.lean#L195) | §23 |
| [`Flat.SccRows.extend`](../frontier/SccRows.lean#L199-L224) (private) · [statement](../frontier/SccRows.lean#L199-L203) · [proof](../frontier/SccRows.lean#L204-L224) | §23 |
| [`Flat.SccRows.Rows.mk`](../frontier/SccRows.lean#L228) | §23 |
| [`Flat.SccRows.Rows`](../frontier/SccRows.lean#L228-L230) | [sccrows L50](sccrows.tex#L50) |
| [`Flat.SccRows.Rows.casesOn`](../frontier/SccRows.lean#L228-L230) | §23 |
| [`Flat.SccRows.Rows.rec`](../frontier/SccRows.lean#L228-L230) | §23 |
| [`Flat.SccRows.Rows.recOn`](../frontier/SccRows.lean#L228-L230) | §23 |
| [`Flat.SccRows.Rows.fwd`](../frontier/SccRows.lean#L229) | §23 |
| [`Flat.SccRows.Rows.rev`](../frontier/SccRows.lean#L230) | §23 |
| [`Flat.SccRows.add`](../frontier/SccRows.lean#L232-L233) | §23 |
| [`Flat.SccRows.emit`](../frontier/SccRows.lean#L235-L262) (private) · [statement](../frontier/SccRows.lean#L235-L239) · [proof](../frontier/SccRows.lean#L240-L262) | [sccrows L59](sccrows.tex#L59) |
| [`Flat.SccRows.clear`](../frontier/SccRows.lean#L268-L320) (private) · [statement](../frontier/SccRows.lean#L268-L274) · [proof](../frontier/SccRows.lean#L275-L320) | [residualrows L30](residualrows.tex#L30), [sccrows L44](sccrows.tex#L44) |
| [`Flat.SccRows.scan`](../frontier/SccRows.lean#L323-L370) (private) · [statement](../frontier/SccRows.lean#L323-L332) · [proof](../frontier/SccRows.lean#L333-L370) | [residualrows L32](residualrows.tex#L32), [sccrows L64](sccrows.tex#L64) |
| [`Flat.SccRows.entry`](../frontier/SccRows.lean#L375-L377) | [sccrows L39](sccrows.tex#L39) |
| [`Flat.SccRows.cost`](../frontier/SccRows.lean#L379) | §23 |
| [`Flat.SccRows.cost_le`](../frontier/SccRows.lean#L382-L384) · [statement](../frontier/SccRows.lean#L382) · [proof](../frontier/SccRows.lean#L383-L384) | [sccrows L23](sccrows.tex#L23), [sccrows L36](sccrows.tex#L36) |
| [`Flat.SccRows.bounded`](../frontier/SccRows.lean#L387-L395) · [statement](../frontier/SccRows.lean#L387-L390) · [proof](../frontier/SccRows.lean#L391-L395) | [sccrows L69](sccrows.tex#L69) |
| [`Flat.SccRows.Built.mk`](../frontier/SccRows.lean#L399) | §23 |
| [`Flat.SccRows.Built`](../frontier/SccRows.lean#L399-L408) | §23 |
| [`Flat.SccRows.Built.casesOn`](../frontier/SccRows.lean#L399-L408) | §23 |
| [`Flat.SccRows.Built.rec`](../frontier/SccRows.lean#L399-L408) | §23 |
| [`Flat.SccRows.Built.recOn`](../frontier/SccRows.lean#L399-L408) | §23 |
| [`Flat.SccRows.Built.pos`](../frontier/SccRows.lean#L400) | §23 |
| [`Flat.SccRows.Built.frame`](../frontier/SccRows.lean#L401) | §23 |
| [`Flat.SccRows.Built.words`](../frontier/SccRows.lean#L402) | §23 |
| [`Flat.SccRows.Built.forward`](../frontier/SccRows.lean#L403) | §23 |
| [`Flat.SccRows.Built.reverse`](../frontier/SccRows.lean#L404) | §23 |
| [`Flat.SccRows.Built.pools`](../frontier/SccRows.lean#L405) | §23 |
| [`Flat.SccRows.Built.trace`](../frontier/SccRows.lean#L406) | §23 |
| [`Flat.SccRows.Built.halt`](../frontier/SccRows.lean#L408) | §23 |
| [`Flat.SccRows.execute`](../frontier/SccRows.lean#L410-L448) · [statement](../frontier/SccRows.lean#L410-L413) · [proof](../frontier/SccRows.lean#L414-L448) | [sccrows L23](sccrows.tex#L23), [sccrows L36](sccrows.tex#L36) |

### [SccReset](../frontier/SccReset.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SccReset.program`](../frontier/SccReset.lean#L18-L20) | [sccreset L3](sccreset.tex#L3) |
| [`Flat.SccReset.fixed`](../frontier/SccReset.lean#L22-L25) · [statement](../frontier/SccReset.lean#L22) · [proof](../frontier/SccReset.lean#L23-L25) | [sccreset L23](sccreset.tex#L23) |
| [`Flat.SccReset.regs`](../frontier/SccReset.lean#L30) | §23 |
| [`Flat.SccReset.entry`](../frontier/SccReset.lean#L32-L33) | [sccreset L3](sccreset.tex#L3) |
| [`Flat.SccReset.cost`](../frontier/SccReset.lean#L35) | §23 |
| [`Flat.SccReset.cost_le`](../frontier/SccReset.lean#L37-L39) · [statement](../frontier/SccReset.lean#L37) · [proof](../frontier/SccReset.lean#L38-L39) | [sccreset L11](sccreset.tex#L11), [sccreset L21](sccreset.tex#L21) |
| [`Flat.SccReset.scratch`](../frontier/SccReset.lean#L41-L45) (private) · [statement](../frontier/SccReset.lean#L41-L42) · [proof](../frontier/SccReset.lean#L43-L45) | §23 |
| [`Flat.SccReset.advance`](../frontier/SccReset.lean#L47-L51) (private) · [statement](../frontier/SccReset.lean#L47-L48) · [proof](../frontier/SccReset.lean#L49-L51) | §23 |
| [`Flat.SccReset.iteration`](../frontier/SccReset.lean#L53-L75) (private) · [statement](../frontier/SccReset.lean#L53-L56) · [proof](../frontier/SccReset.lean#L57-L75) | [sccreset L29](sccreset.tex#L29) |
| [`Flat.SccReset.scan`](../frontier/SccReset.lean#L78-L112) (private) · [statement](../frontier/SccReset.lean#L78-L81) · [proof](../frontier/SccReset.lean#L82-L112) | [sccreset L21](sccreset.tex#L21) |
| [`Flat.SccReset.Cleared.mk`](../frontier/SccReset.lean#L114) | §23 |
| [`Flat.SccReset.Cleared`](../frontier/SccReset.lean#L114-L121) | §23 |
| [`Flat.SccReset.Cleared.casesOn`](../frontier/SccReset.lean#L114-L121) | §23 |
| [`Flat.SccReset.Cleared.rec`](../frontier/SccReset.lean#L114-L121) | §23 |
| [`Flat.SccReset.Cleared.recOn`](../frontier/SccReset.lean#L114-L121) | §23 |
| [`Flat.SccReset.Cleared.words`](../frontier/SccReset.lean#L115) | §23 |
| [`Flat.SccReset.Cleared.frame`](../frontier/SccReset.lean#L116) | §23 |
| [`Flat.SccReset.Cleared.zero`](../frontier/SccReset.lean#L117) | §23 |
| [`Flat.SccReset.Cleared.trace`](../frontier/SccReset.lean#L118) | §23 |
| [`Flat.SccReset.Cleared.halt`](../frontier/SccReset.lean#L120) | §23 |
| [`Flat.SccReset.Cleared.untouched`](../frontier/SccReset.lean#L121) | §23 |
| [`Flat.SccReset.bounded`](../frontier/SccReset.lean#L123-L130) · [statement](../frontier/SccReset.lean#L123-L125) · [proof](../frontier/SccReset.lean#L126-L130) | [sccreset L37](sccreset.tex#L37) |
| [`Flat.SccReset.execute`](../frontier/SccReset.lean#L132-L145) · [statement](../frontier/SccReset.lean#L132-L134) · [proof](../frontier/SccReset.lean#L135-L145) | [sccreset L11](sccreset.tex#L11), [sccreset L21](sccreset.tex#L21) |

### [PivotScan](../frontier/PivotScan.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.PivotScan.grow`](../frontier/PivotScan.lean#L25-L34) (private) · [statement](../frontier/PivotScan.lean#L25-L26) · [proof](../frontier/PivotScan.lean#L27-L34) | §23 |
| [`Flat.PivotScan.build`](../frontier/PivotScan.lean#L36-L59) (private) · [statement](../frontier/PivotScan.lean#L36-L38) · [proof](../frontier/PivotScan.lean#L39-L59) | §23 |
| [`Flat.PivotScan.rows`](../frontier/PivotScan.lean#L61-L64) · [statement](../frontier/PivotScan.lean#L61-L62) · [proof](../frontier/PivotScan.lean#L63-L64) | [pivotscan L29](pivotscan.tex#L29) |
| [`Flat.PivotScan.rank_spec`](../frontier/PivotScan.lean#L66-L67) · [statement](../frontier/PivotScan.lean#L66) · [proof](../frontier/PivotScan.lean#L67) | [pivotscan L17](pivotscan.tex#L17), [pivotscan L24](pivotscan.tex#L24) |
| [`Flat.PivotScan.walk`](../frontier/PivotScan.lean#L70-L83) · [statement](../frontier/PivotScan.lean#L70-L71) · [proof](../frontier/PivotScan.lean#L72-L83) | [pivotscan L37](pivotscan.tex#L37) |
| [`Flat.PivotScan.tied`](../frontier/PivotScan.lean#L85-L94) · [statement](../frontier/PivotScan.lean#L85-L86) · [proof](../frontier/PivotScan.lean#L87-L94) | [pivotscan L41](pivotscan.tex#L41) |
| [`Flat.PivotScan.pivot_eq`](../frontier/PivotScan.lean#L96-L111) · [statement](../frontier/PivotScan.lean#L96-L98) · [proof](../frontier/PivotScan.lean#L99-L111) | [pivotscan L17](pivotscan.tex#L17), [pivotscan L24](pivotscan.tex#L24) |
| [`Flat.PivotScan.lower_detail`](../frontier/PivotScan.lean#L113-L118) · [statement](../frontier/PivotScan.lean#L113-L114) · [proof](../frontier/PivotScan.lean#L115-L118) | [pivotscan L79](pivotscan.tex#L79), [pivotscan L84](pivotscan.tex#L84) |
| [`Flat.PivotScan.lower`](../frontier/PivotScan.lean#L120-L123) · [statement](../frontier/PivotScan.lean#L120) · [proof](../frontier/PivotScan.lean#L121-L123) | [pivotscan L79](pivotscan.tex#L79), [pivotscan L84](pivotscan.tex#L84) |
| [`Flat.PivotScan.encode`](../frontier/PivotScan.lean#L130-L132) | [pivotreply L3](pivotreply.tex#L3), [pivotscan L47](pivotscan.tex#L47) |
| [`Flat.PivotScan.program`](../frontier/PivotScan.lean#L137-L141) | [pivotscan L47](pivotscan.tex#L47) |
| [`Flat.PivotScan.fixed`](../frontier/PivotScan.lean#L143-L146) · [statement](../frontier/PivotScan.lean#L143) · [proof](../frontier/PivotScan.lean#L144-L146) | [pivotscan L52](pivotscan.tex#L52) |
| [`Flat.PivotScan.ticks`](../frontier/PivotScan.lean#L148-L150) | §23 |
| [`Flat.PivotScan.ticks_eq`](../frontier/PivotScan.lean#L153-L167) · [statement](../frontier/PivotScan.lean#L153-L156) · [proof](../frontier/PivotScan.lean#L157-L167) | [pivotscan L71](pivotscan.tex#L71) |
| [`Flat.PivotScan.cost`](../frontier/PivotScan.lean#L169) | §23 |
| [`Flat.PivotScan.cost_le`](../frontier/PivotScan.lean#L171-L180) · [statement](../frontier/PivotScan.lean#L171-L172) · [proof](../frontier/PivotScan.lean#L173-L180) | [pivotscan L55](pivotscan.tex#L55), [pivotscan L63](pivotscan.tex#L63) |
| [`Flat.PivotScan.cost_vol`](../frontier/PivotScan.lean#L182-L185) · [statement](../frontier/PivotScan.lean#L182) · [proof](../frontier/PivotScan.lean#L183-L185) | §23 |
| [`Flat.PivotScan.regs`](../frontier/PivotScan.lean#L187-L188) (private) | §23 |
| [`Flat.PivotScan.entry`](../frontier/PivotScan.lean#L190-L192) | [pivotscan L47](pivotscan.tex#L47) |
| [`Flat.PivotScan.eqRegs`](../frontier/PivotScan.lean#L194-L196) (private) · [statement](../frontier/PivotScan.lean#L194-L195) · [proof](../frontier/PivotScan.lean#L196) | §23 |
| [`Flat.PivotScan.load`](../frontier/PivotScan.lean#L200-L204) (private) · [statement](../frontier/PivotScan.lean#L200-L202) · [proof](../frontier/PivotScan.lean#L203-L204) | §23 |
| [`Flat.PivotScan.add`](../frontier/PivotScan.lean#L206-L211) (private) · [statement](../frontier/PivotScan.lean#L206-L209) · [proof](../frontier/PivotScan.lean#L210-L211) | §23 |
| [`Flat.PivotScan.record`](../frontier/PivotScan.lean#L213-L262) (private) · [statement](../frontier/PivotScan.lean#L213-L215) · [proof](../frontier/PivotScan.lean#L216-L262) | §23 |
| [`Flat.PivotScan.loop`](../frontier/PivotScan.lean#L266-L312) (private) · [statement](../frontier/PivotScan.lean#L266-L272) · [proof](../frontier/PivotScan.lean#L273-L312) | §23 |
| [`Flat.PivotScan.unchanged`](../frontier/PivotScan.lean#L315-L336) (private) · [statement](../frontier/PivotScan.lean#L315-L316) · [proof](../frontier/PivotScan.lean#L317-L336) | §23 |
| [`Flat.PivotScan.read_only`](../frontier/PivotScan.lean#L338-L342) · [statement](../frontier/PivotScan.lean#L338-L339) · [proof](../frontier/PivotScan.lean#L340-L342) | [pivotscan L74](pivotscan.tex#L74) |
| [`Flat.PivotScan.bounded`](../frontier/PivotScan.lean#L344-L351) · [statement](../frontier/PivotScan.lean#L344-L346) · [proof](../frontier/PivotScan.lean#L347-L351) | [pivotscan L75](pivotscan.tex#L75) |
| [`Flat.PivotScan.Scanned.mk`](../frontier/PivotScan.lean#L356) | §23 |
| [`Flat.PivotScan.Scanned`](../frontier/PivotScan.lean#L356-L359) | §23 |
| [`Flat.PivotScan.Scanned.casesOn`](../frontier/PivotScan.lean#L356-L359) | §23 |
| [`Flat.PivotScan.Scanned.rec`](../frontier/PivotScan.lean#L356-L359) | §23 |
| [`Flat.PivotScan.Scanned.recOn`](../frontier/PivotScan.lean#L356-L359) | §23 |
| [`Flat.PivotScan.Scanned.start`](../frontier/PivotScan.lean#L357) | §23 |
| [`Flat.PivotScan.Scanned.trace`](../frontier/PivotScan.lean#L358) | §23 |
| [`Flat.PivotScan.execute`](../frontier/PivotScan.lean#L361-L371) · [statement](../frontier/PivotScan.lean#L361-L364) · [proof](../frontier/PivotScan.lean#L365-L371) | [pivotscan L55](pivotscan.tex#L55), [pivotscan L63](pivotscan.tex#L63) |
| [`Flat.PivotScan.Scanned.halt`](../frontier/PivotScan.lean#L373-L378) · [statement](../frontier/PivotScan.lean#L373-L375) · [proof](../frontier/PivotScan.lean#L376-L378) | [pivotscan L55](pivotscan.tex#L55), [pivotscan L63](pivotscan.tex#L63) |

### [Pivot](../frontier/Pivot.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Pivot.base`](../frontier/Pivot.lean#L24) | [pivot L3](pivot.tex#L3) |
| [`Flat.Pivot.low`](../frontier/Pivot.lean#L26-L29) · [statement](../frontier/Pivot.lean#L26) · [proof](../frontier/Pivot.lean#L27-L29) | §23 |
| [`Flat.Pivot.room`](../frontier/Pivot.lean#L31-L37) · [statement](../frontier/Pivot.lean#L31) · [proof](../frontier/Pivot.lean#L32-L37) | [pivot L28](pivot.tex#L28), [pivot L38](pivot.tex#L38) |
| [`Flat.Pivot.graph_frame`](../frontier/Pivot.lean#L39-L44) (private) · [statement](../frontier/Pivot.lean#L39-L40) · [proof](../frontier/Pivot.lean#L41-L44) | §23 |
| [`Flat.Pivot.reverseSpace`](../frontier/Pivot.lean#L46-L52) (private) · [statement](../frontier/Pivot.lean#L46-L47) · [proof](../frontier/Pivot.lean#L48-L52) | §23 |
| [`Flat.Pivot.forwardSpace`](../frontier/Pivot.lean#L54-L57) (private) · [statement](../frontier/Pivot.lean#L54-L55) · [proof](../frontier/Pivot.lean#L56-L57) | §23 |
| [`Flat.Pivot.roots`](../frontier/Pivot.lean#L62-L63) | §23 |
| [`Flat.Pivot.second_input`](../frontier/Pivot.lean#L65-L71) (private) · [statement](../frontier/Pivot.lean#L65-L68) · [proof](../frontier/Pivot.lean#L69-L71) | §23 |
| [`Flat.Pivot.roots_length`](../frontier/Pivot.lean#L75-L76) · [statement](../frontier/Pivot.lean#L75) · [proof](../frontier/Pivot.lean#L76) | [pivot L49](pivot.tex#L49) |
| [`Flat.Pivot.ranks`](../frontier/Pivot.lean#L78-L85) · [statement](../frontier/Pivot.lean#L78-L80) · [proof](../frontier/Pivot.lean#L81-L85) | [pivot L58](pivot.tex#L58) |
| [`Flat.Pivot.charge`](../frontier/Pivot.lean#L88-L90) | §23 |
| [`Flat.Pivot.charge_detail`](../frontier/Pivot.lean#L93-L97) · [statement](../frontier/Pivot.lean#L93-L94) · [proof](../frontier/Pivot.lean#L95-L97) | [pivot L68](pivot.tex#L68), [pivot L75](pivot.tex#L75) |
| [`Flat.Pivot.charge_vol`](../frontier/Pivot.lean#L100-L103) · [statement](../frontier/Pivot.lean#L100) · [proof](../frontier/Pivot.lean#L101-L103) | §23 |
| [`Flat.Pivot.charge_sharp`](../frontier/Pivot.lean#L105-L109) · [statement](../frontier/Pivot.lean#L105-L106) · [proof](../frontier/Pivot.lean#L107-L109) | [pivot L68](pivot.tex#L68), [pivot L75](pivot.tex#L75) |
| [`Flat.Pivot.charge_le`](../frontier/Pivot.lean#L111-L113) · [statement](../frontier/Pivot.lean#L111) · [proof](../frontier/Pivot.lean#L112-L113) | [pivot L72](pivot.tex#L72) |
| [`Flat.Pivot.Computed.mk`](../frontier/Pivot.lean#L117) | §23 |
| [`Flat.Pivot.Computed`](../frontier/Pivot.lean#L117-L136) | [pivot L3](pivot.tex#L3) |
| [`Flat.Pivot.Computed.casesOn`](../frontier/Pivot.lean#L117-L136) | §23 |
| [`Flat.Pivot.Computed.rec`](../frontier/Pivot.lean#L117-L136) | §23 |
| [`Flat.Pivot.Computed.recOn`](../frontier/Pivot.lean#L117-L136) | §23 |
| [`Flat.Pivot.Computed.frame`](../frontier/Pivot.lean#L118) | §23 |
| [`Flat.Pivot.Computed.words`](../frontier/Pivot.lean#L119) | §23 |
| [`Flat.Pivot.Computed.graph`](../frontier/Pivot.lean#L120) | §23 |
| [`Flat.Pivot.Computed.labels`](../frontier/Pivot.lean#L121) | §23 |
| [`Flat.Pivot.Computed.trace`](../frontier/Pivot.lean#L122) | §23 |
| [`Flat.Pivot.Computed.halt`](../frontier/Pivot.lean#L134) | §23 |
| [`Flat.Pivot.execute`](../frontier/Pivot.lean#L138-L190) · [statement](../frontier/Pivot.lean#L138-L140) · [proof](../frontier/Pivot.lean#L141-L190) | [pivot L28](pivot.tex#L28), [pivot L38](pivot.tex#L38) |
| [`Flat.Pivot.Computed.reply`](../frontier/Pivot.lean#L195-L205) · [statement](../frontier/Pivot.lean#L195-L200) · [proof](../frontier/Pivot.lean#L201-L205) | [pivot L64](pivot.tex#L64) |
| [`Flat.Pivot.Computed.measured`](../frontier/Pivot.lean#L209-L251) · [statement](../frontier/Pivot.lean#L209-L231) · [proof](../frontier/Pivot.lean#L232-L251) | [pivot L68](pivot.tex#L68), [pivot L75](pivot.tex#L75) |

### [PivotReply](../frontier/PivotReply.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.PivotReply.program`](../frontier/PivotReply.lean#L20-L25) | §23 |
| [`Flat.PivotReply.fixed`](../frontier/PivotReply.lean#L27-L30) · [statement](../frontier/PivotReply.lean#L27) · [proof](../frontier/PivotReply.lean#L28-L30) | [pivotreply L12](pivotreply.tex#L12), [pivotreply L21](pivotreply.tex#L21) |
| [`Flat.PivotReply.entry`](../frontier/PivotReply.lean#L32) | [pivotreply L3](pivotreply.tex#L3) |
| [`Flat.PivotReply.cost`](../frontier/PivotReply.lean#L34) | §23 |
| [`Flat.PivotReply.cost_le`](../frontier/PivotReply.lean#L36) · [statement](../frontier/PivotReply.lean#L36) · [proof](../frontier/PivotReply.lean#L36) | [splitpivot L57](splitpivot.tex#L57) |
| [`Flat.PivotReply.entry_bounded`](../frontier/PivotReply.lean#L38-L39) · [statement](../frontier/PivotReply.lean#L38-L39) · [proof](../frontier/PivotReply.lean#L39) | §23 |
| [`Flat.PivotReply.encode_fits`](../frontier/PivotReply.lean#L41-L45) · [statement](../frontier/PivotReply.lean#L41-L42) · [proof](../frontier/PivotReply.lean#L43-L45) | §23 |
| [`Flat.PivotReply.reset`](../frontier/PivotReply.lean#L47-L54) (private) · [statement](../frontier/PivotReply.lean#L47-L48) · [proof](../frontier/PivotReply.lean#L49-L54) | §23 |
| [`Flat.PivotReply.execute`](../frontier/PivotReply.lean#L56-L86) · [statement](../frontier/PivotReply.lean#L56-L57) · [proof](../frontier/PivotReply.lean#L58-L86) | [pivotreply L12](pivotreply.tex#L12), [pivotreply L21](pivotreply.tex#L21) |
| [`Flat.PivotReply.finish`](../frontier/PivotReply.lean#L88-L90) · [statement](../frontier/PivotReply.lean#L88-L89) · [proof](../frontier/PivotReply.lean#L90) | §23 |
| [`Flat.PivotReply.halt`](../frontier/PivotReply.lean#L92-L96) · [statement](../frontier/PivotReply.lean#L92-L94) · [proof](../frontier/PivotReply.lean#L95-L96) | §23 |
| [`Flat.PivotReply.bounded`](../frontier/PivotReply.lean#L98-L100) · [statement](../frontier/PivotReply.lean#L98-L99) · [proof](../frontier/PivotReply.lean#L100) | [pivotreply L34](pivotreply.tex#L34) |
| [`Flat.PivotReply.at_entry`](../frontier/PivotReply.lean#L105-L109) · [statement](../frontier/PivotReply.lean#L105-L108) · [proof](../frontier/PivotReply.lean#L109) | §23 |
| [`Flat.PivotReply.halt_fits`](../frontier/PivotReply.lean#L111-L114) (private) · [statement](../frontier/PivotReply.lean#L111-L112) · [proof](../frontier/PivotReply.lean#L113-L114) | §23 |
| [`Flat.PivotReply.scanned_fits`](../frontier/PivotReply.lean#L119-L122) · [statement](../frontier/PivotReply.lean#L119-L120) · [proof](../frontier/PivotReply.lean#L121-L122) | [pivotreply L32](pivotreply.tex#L32) |
| [`Flat.PivotReply.handoff`](../frontier/PivotReply.lean#L127-L144) · [statement](../frontier/PivotReply.lean#L127-L137) · [proof](../frontier/PivotReply.lean#L138-L144) | [pivotreply L12](pivotreply.tex#L12), [pivotreply L21](pivotreply.tex#L21) |

### [SplitPivot](../frontier/SplitPivot.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.SplitPivot.rounds`](../frontier/SplitPivot.lean#L18-L22) | [splitpivot L55](splitpivot.tex#L55) |
| [`Flat.SplitPivot.charge`](../frontier/SplitPivot.lean#L24-L26) | §23 |
| [`Flat.SplitPivot.charge_le`](../frontier/SplitPivot.lean#L28-L37) · [statement](../frontier/SplitPivot.lean#L28) · [proof](../frontier/SplitPivot.lean#L29-L37) | [splitpivot L46](splitpivot.tex#L46), [splitpivot L52](splitpivot.tex#L52) |
| [`Flat.SplitPivot.Started.mk`](../frontier/SplitPivot.lean#L39) | §23 |
| [`Flat.SplitPivot.Started`](../frontier/SplitPivot.lean#L39-L60) | [splitpivot L3](splitpivot.tex#L3) |
| [`Flat.SplitPivot.Started.casesOn`](../frontier/SplitPivot.lean#L39-L60) | §23 |
| [`Flat.SplitPivot.Started.rec`](../frontier/SplitPivot.lean#L39-L60) | §23 |
| [`Flat.SplitPivot.Started.recOn`](../frontier/SplitPivot.lean#L39-L60) | §23 |
| [`Flat.SplitPivot.Started.trace`](../frontier/SplitPivot.lean#L40) | §23 |
| [`Flat.SplitPivot.Started.ready`](../frontier/SplitPivot.lean#L57) | §23 |
| [`Flat.SplitPivot.Started.words`](../frontier/SplitPivot.lean#L58) | §23 |
| [`Flat.SplitPivot.Started.keep`](../frontier/SplitPivot.lean#L59) | §23 |
| [`Flat.SplitPivot.Started.graph`](../frontier/SplitPivot.lean#L60) | §23 |
| [`Flat.SplitPivot.execute`](../frontier/SplitPivot.lean#L62-L90) · [statement](../frontier/SplitPivot.lean#L62-L64) · [proof](../frontier/SplitPivot.lean#L65-L90) | [splitpivot L10](splitpivot.tex#L10), [splitpivot L20](splitpivot.tex#L20) |

### [Publish](../frontier/Publish.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Publish.program`](../frontier/Publish.lean#L14-L16) | [publish L3](publish.tex#L3) |
| [`Flat.Publish.fixed`](../frontier/Publish.lean#L18-L21) · [statement](../frontier/Publish.lean#L18) · [proof](../frontier/Publish.lean#L19-L21) | [publish L27](publish.tex#L27) |
| [`Flat.Publish.bank`](../frontier/Publish.lean#L23) | §23 |
| [`Flat.Publish.cost`](../frontier/Publish.lean#L28) | [restoration L110](restoration.tex#L110) |
| [`Flat.Publish.Trace`](../frontier/Publish.lean#L32-L39) | [publish L3](publish.tex#L3) |
| [`Flat.Publish.Trace.casesOn`](../frontier/Publish.lean#L32-L39) | §23 |
| [`Flat.Publish.Trace.rec`](../frontier/Publish.lean#L32-L39) | §23 |
| [`Flat.Publish.Trace.recOn`](../frontier/Publish.lean#L32-L39) | §23 |
| [`Flat.Publish.Trace.done`](../frontier/Publish.lean#L33-L34) | §23 |
| [`Flat.Publish.Trace.more`](../frontier/Publish.lean#L35-L39) | §23 |
| [`Flat.Publish.load`](../frontier/Publish.lean#L41-L62) (private) · [statement](../frontier/Publish.lean#L41-L42) · [proof](../frontier/Publish.lean#L43-L62) | [publish L34](publish.tex#L34) |
| [`Flat.Publish.save`](../frontier/Publish.lean#L64-L81) (private) · [statement](../frontier/Publish.lean#L64-L66) · [proof](../frontier/Publish.lean#L67-L81) | [publish L34](publish.tex#L34) |
| [`Flat.Publish.scan`](../frontier/Publish.lean#L83-L112) (private) · [statement](../frontier/Publish.lean#L83-L87) · [proof](../frontier/Publish.lean#L88-L112) | [publish L25](publish.tex#L25) |
| [`Flat.Publish.start`](../frontier/Publish.lean#L114-L115) | §23 |
| [`Flat.Publish.Written.mk`](../frontier/Publish.lean#L117) | §23 |
| [`Flat.Publish.Written`](../frontier/Publish.lean#L117-L123) | [publish L26](publish.tex#L26) |
| [`Flat.Publish.Written.casesOn`](../frontier/Publish.lean#L117-L123) | §23 |
| [`Flat.Publish.Written.rec`](../frontier/Publish.lean#L117-L123) | §23 |
| [`Flat.Publish.Written.recOn`](../frontier/Publish.lean#L117-L123) | §23 |
| [`Flat.Publish.Written.initial`](../frontier/Publish.lean#L119) | §23 |
| [`Flat.Publish.Written.trace`](../frontier/Publish.lean#L120) | §23 |
| [`Flat.Publish.Written.result`](../frontier/Publish.lean#L121) | §23 |
| [`Flat.Publish.Written.frame`](../frontier/Publish.lean#L122) | §23 |
| [`Flat.Publish.Written.words`](../frontier/Publish.lean#L123) | §23 |
| [`Flat.Publish.execute`](../frontier/Publish.lean#L125-L146) · [statement](../frontier/Publish.lean#L125-L128) · [proof](../frontier/Publish.lean#L129-L146) | [publish L13](publish.tex#L13), [publish L25](publish.tex#L25), [regiontest L29](regiontest.tex#L29) |

### [Restoration](../frontier/Restoration.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Restoration.Result`](../frontier/Restoration.lean#L23) | §23 |
| [`Flat.Restoration.Frames`](../frontier/Restoration.lean#L24) | §23 |
| [`Flat.Restoration.flag`](../frontier/Restoration.lean#L29-L30) | §23 |
| [`Flat.Restoration.continuation`](../frontier/Restoration.lean#L32-L33) | §23 |
| [`Flat.Restoration.insert`](../frontier/Restoration.lean#L35-L37) | §23 |
| [`Flat.Restoration.insert_eq`](../frontier/Restoration.lean#L39-L49) · [statement](../frontier/Restoration.lean#L39-L41) · [proof](../frontier/Restoration.lean#L42-L49) | [restoration L140](restoration.tex#L140) |
| [`Flat.Restoration.unwind`](../frontier/Restoration.lean#L51-L58) | §23 |
| [`Flat.Restoration.trials`](../frontier/Restoration.lean#L60-L68) | [restoration L105](restoration.tex#L105) |
| [`Flat.Restoration.unwind_eq`](../frontier/Restoration.lean#L70-L84) · [statement](../frontier/Restoration.lean#L70-L72) · [proof](../frontier/Restoration.lean#L73-L84) | [restoration L144](restoration.tex#L144) |
| [`Flat.Restoration.seedTime`](../frontier/Restoration.lean#L88-L89) | §23 |
| [`Flat.Restoration.archiveTime`](../frontier/Restoration.lean#L91-L92) | §23 |
| [`Flat.Restoration.archive_le`](../frontier/Restoration.lean#L95-L103) · [statement](../frontier/Restoration.lean#L95-L96) · [proof](../frontier/Restoration.lean#L97-L103) | [restoration L129](restoration.tex#L129) |
| [`Flat.Restoration.unwind_budget`](../frontier/Restoration.lean#L105-L115) · [statement](../frontier/Restoration.lean#L105-L107) · [proof](../frontier/Restoration.lean#L108-L115) | §23 |
| [`Flat.Restoration.trials_eq`](../frontier/Restoration.lean#L117-L134) · [statement](../frontier/Restoration.lean#L117-L120) · [proof](../frontier/Restoration.lean#L121-L134) | [restoration L124](restoration.tex#L124), [restoration L157](restoration.tex#L157) |
| [`Flat.Restoration.result`](../frontier/Restoration.lean#L136-L137) | §23 |
| [`Flat.Restoration.charge`](../frontier/Restoration.lean#L139-L141) | [restoration L105](restoration.tex#L105) |
| [`Flat.Restoration.result_eq`](../frontier/Restoration.lean#L143-L145) · [statement](../frontier/Restoration.lean#L143-L144) · [proof](../frontier/Restoration.lean#L145) | [restoration L119](restoration.tex#L119), [restoration L124](restoration.tex#L124) |
| [`Flat.Restoration.charge_le`](../frontier/Restoration.lean#L147-L153) · [statement](../frontier/Restoration.lean#L147-L148) · [proof](../frontier/Restoration.lean#L149-L153) | [restoration L119](restoration.tex#L119), [restoration L124](restoration.tex#L124) |
| [`Flat.Restoration.clearProgram`](../frontier/Restoration.lean#L159-L161) | §23 |
| [`Flat.Restoration.clearing`](../frontier/Restoration.lean#L163) (private) | §23 |
| [`Flat.Restoration.cleared`](../frontier/Restoration.lean#L165-L166) | §23 |
| [`Flat.Restoration.firstKey`](../frontier/Restoration.lean#L168-L194) (private) · [statement](../frontier/Restoration.lean#L168-L170) · [proof](../frontier/Restoration.lean#L171-L194) | §23 |
| [`Flat.Restoration.clearLoop`](../frontier/Restoration.lean#L196-L231) (private) · [statement](../frontier/Restoration.lean#L196-L200) · [proof](../frontier/Restoration.lean#L201-L231) | §23 |
| [`Flat.Restoration.Cleared.mk`](../frontier/Restoration.lean#L233) | §23 |
| [`Flat.Restoration.Cleared`](../frontier/Restoration.lean#L233-L238) | §23 |
| [`Flat.Restoration.Cleared.casesOn`](../frontier/Restoration.lean#L233-L238) | §23 |
| [`Flat.Restoration.Cleared.rec`](../frontier/Restoration.lean#L233-L238) | §23 |
| [`Flat.Restoration.Cleared.recOn`](../frontier/Restoration.lean#L233-L238) | §23 |
| [`Flat.Restoration.Cleared.zero`](../frontier/Restoration.lean#L234) | §23 |
| [`Flat.Restoration.Cleared.frame`](../frontier/Restoration.lean#L235) | §23 |
| [`Flat.Restoration.Cleared.words`](../frontier/Restoration.lean#L236) | §23 |
| [`Flat.Restoration.Cleared.trace`](../frontier/Restoration.lean#L237) | §23 |
| [`Flat.Restoration.clear`](../frontier/Restoration.lean#L240-L249) · [statement](../frontier/Restoration.lean#L240-L242) · [proof](../frontier/Restoration.lean#L243-L249) | §23 |
| [`Flat.Restoration.Cleared.halt`](../frontier/Restoration.lean#L251-L255) · [statement](../frontier/Restoration.lean#L251-L253) · [proof](../frontier/Restoration.lean#L254-L255) | [restoration L37](restoration.tex#L37) |
| [`Flat.Restoration.clear_bounded`](../frontier/Restoration.lean#L257-L265) · [statement](../frontier/Restoration.lean#L257-L258) · [proof](../frontier/Restoration.lean#L259-L265) | [restoration L61](restoration.tex#L61) |
| [`Flat.Restoration.base`](../frontier/Restoration.lean#L270) | §23 |
| [`Flat.Restoration.large`](../frontier/Restoration.lean#L272-L275) (private) · [statement](../frontier/Restoration.lean#L272) · [proof](../frontier/Restoration.lean#L273-L275) | §23 |
| [`Flat.Restoration.fit`](../frontier/Restoration.lean#L277-L278) (private) · [statement](../frontier/Restoration.lean#L277) · [proof](../frontier/Restoration.lean#L278) | §23 |
| [`Flat.Restoration.header`](../frontier/Restoration.lean#L280) | §23 |
| [`Flat.Restoration.headData`](../frontier/Restoration.lean#L281) | §23 |
| [`Flat.Restoration.Head.mk`](../frontier/Restoration.lean#L283) | §23 |
| [`Flat.Restoration.Head`](../frontier/Restoration.lean#L283-L287) | §23 |
| [`Flat.Restoration.Head.casesOn`](../frontier/Restoration.lean#L283-L287) | §23 |
| [`Flat.Restoration.Head.rec`](../frontier/Restoration.lean#L283-L287) | §23 |
| [`Flat.Restoration.Head.recOn`](../frontier/Restoration.lean#L283-L287) | §23 |
| [`Flat.Restoration.Head.step`](../frontier/Restoration.lean#L284) | §23 |
| [`Flat.Restoration.Head.halt`](../frontier/Restoration.lean#L285) | §23 |
| [`Flat.Restoration.Head.write`](../frontier/Restoration.lean#L286) | §23 |
| [`Flat.Restoration.Head.frame`](../frontier/Restoration.lean#L287) | §23 |
| [`Flat.Restoration.make_header`](../frontier/Restoration.lean#L289-L292) · [statement](../frontier/Restoration.lean#L289) · [proof](../frontier/Restoration.lean#L290-L292) | §23 |
| [`Flat.Restoration.Location.mk`](../frontier/Restoration.lean#L296) | §23 |
| [`Flat.Restoration.Location`](../frontier/Restoration.lean#L296-L303) | [restoration L56](restoration.tex#L56) |
| [`Flat.Restoration.Location.casesOn`](../frontier/Restoration.lean#L296-L303) | §23 |
| [`Flat.Restoration.Location.rec`](../frontier/Restoration.lean#L296-L303) | §23 |
| [`Flat.Restoration.Location.recOn`](../frontier/Restoration.lean#L296-L303) | §23 |
| [`Flat.Restoration.Location.valid`](../frontier/Restoration.lean#L298) | §23 |
| [`Flat.Restoration.Location.vol`](../frontier/Restoration.lean#L299) | §23 |
| [`Flat.Restoration.Location.pivot`](../frontier/Restoration.lean#L300) | §23 |
| [`Flat.Restoration.Location.diagonal`](../frontier/Restoration.lean#L301) | §23 |
| [`Flat.Restoration.Location.arcs`](../frontier/Restoration.lean#L302) | §23 |
| [`Flat.Restoration.Located`](../frontier/Restoration.lean#L305-L306) | §23 |
| [`Flat.Restoration.Location.frame`](../frontier/Restoration.lean#L308-L314) · [statement](../frontier/Restoration.lean#L308-L309) · [proof](../frontier/Restoration.lean#L310-L314) | §23 |
| [`Flat.Restoration.Located.frame`](../frontier/Restoration.lean#L316-L317) · [statement](../frontier/Restoration.lean#L316-L317) · [proof](../frontier/Restoration.lean#L317) | §23 |
| [`Flat.Restoration.validAt`](../frontier/Restoration.lean#L321-L328) (private) · [statement](../frontier/Restoration.lean#L321-L322) · [proof](../frontier/Restoration.lean#L323-L328) | §23 |
| [`Flat.Restoration.Archive`](../frontier/Restoration.lean#L333-L341) | §23 |
| [`Flat.Restoration.Archive.casesOn`](../frontier/Restoration.lean#L333-L341) | §23 |
| [`Flat.Restoration.Archive.rec`](../frontier/Restoration.lean#L333-L341) | §23 |
| [`Flat.Restoration.Archive.recOn`](../frontier/Restoration.lean#L333-L341) | §23 |
| [`Flat.Restoration.Archive.empty`](../frontier/Restoration.lean#L334-L336) | §23 |
| [`Flat.Restoration.Archive.save`](../frontier/Restoration.lean#L337-L341) | §23 |
| [`Flat.Restoration.Head.run`](../frontier/Restoration.lean#L342-L344) · [statement](../frontier/Restoration.lean#L342-L343) · [proof](../frontier/Restoration.lean#L344) | §23 |
| [`Flat.Restoration.header_bounded`](../frontier/Restoration.lean#L346-L353) · [statement](../frontier/Restoration.lean#L346-L347) · [proof](../frontier/Restoration.lean#L348-L353) | [restoration L62](restoration.tex#L62) |
| [`Flat.Restoration.archive`](../frontier/Restoration.lean#L356-L429) (private) · [statement](../frontier/Restoration.lean#L356-L360) · [proof](../frontier/Restoration.lean#L361-L429) | §23 |
| [`Flat.Restoration.Seed`](../frontier/Restoration.lean#L433-L443) | §23 |
| [`Flat.Restoration.Archive.runs`](../frontier/Restoration.lean#L445-L464) · [statement](../frontier/Restoration.lean#L445-L452) · [proof](../frontier/Restoration.lean#L453-L464) | [restoration L52](restoration.tex#L52) |
| [`Flat.Restoration.other`](../frontier/Restoration.lean#L469) | §23 |
| [`Flat.Restoration.other_range`](../frontier/Restoration.lean#L471-L474) · [statement](../frontier/Restoration.lean#L471-L472) · [proof](../frontier/Restoration.lean#L473-L474) | §23 |
| [`Flat.Restoration.delivered`](../frontier/Restoration.lean#L480-L485) | [restoration L84](restoration.tex#L84) |
| [`Flat.Restoration.Delivery`](../frontier/Restoration.lean#L489-L494) | [restoration L78](restoration.tex#L78) |
| [`Flat.Restoration.Applied.mk`](../frontier/Restoration.lean#L496) | §23 |
| [`Flat.Restoration.Applied`](../frontier/Restoration.lean#L496-L513) | [ascent L35](ascent.tex#L35), [restoration L87](restoration.tex#L87) |
| [`Flat.Restoration.Applied.casesOn`](../frontier/Restoration.lean#L496-L513) | §23 |
| [`Flat.Restoration.Applied.rec`](../frontier/Restoration.lean#L496-L513) | §23 |
| [`Flat.Restoration.Applied.recOn`](../frontier/Restoration.lean#L496-L513) | §23 |
| [`Flat.Restoration.Applied.site`](../frontier/Restoration.lean#L498) | §23 |
| [`Flat.Restoration.Applied.input`](../frontier/Restoration.lean#L499) | §23 |
| [`Flat.Restoration.Applied.bound`](../frontier/Restoration.lean#L500) | §23 |
| [`Flat.Restoration.Applied.words`](../frontier/Restoration.lean#L501) | §23 |
| [`Flat.Restoration.Applied.run`](../frontier/Restoration.lean#L502) | §23 |
| [`Flat.Restoration.act`](../frontier/Restoration.lean#L515-L560) (private) · [statement](../frontier/Restoration.lean#L515-L519) · [proof](../frontier/Restoration.lean#L520-L560) | [restoration L32](restoration.tex#L32) |
| [`Flat.Restoration.bank`](../frontier/Restoration.lean#L562-L564) | §23 |
| [`Flat.Restoration.bank_range`](../frontier/Restoration.lean#L567-L571) · [statement](../frontier/Restoration.lean#L567-L568) · [proof](../frontier/Restoration.lean#L569-L571) | §23 |
| [`Flat.Restoration.Ascent`](../frontier/Restoration.lean#L576-L584) | [restoration L87](restoration.tex#L87) |
| [`Flat.Restoration.Ascent.casesOn`](../frontier/Restoration.lean#L576-L584) | §23 |
| [`Flat.Restoration.Ascent.rec`](../frontier/Restoration.lean#L576-L584) | §23 |
| [`Flat.Restoration.Ascent.recOn`](../frontier/Restoration.lean#L576-L584) | §23 |
| [`Flat.Restoration.Ascent.nil`](../frontier/Restoration.lean#L577) | §23 |
| [`Flat.Restoration.Ascent.skip`](../frontier/Restoration.lean#L578-L580) | §23 |
| [`Flat.Restoration.Ascent.use`](../frontier/Restoration.lean#L581-L584) | §23 |
| [`Flat.Restoration.ascend`](../frontier/Restoration.lean#L587-L610) (private) · [statement](../frontier/Restoration.lean#L587-L590) · [proof](../frontier/Restoration.lean#L591-L610) | §23 |
| [`Flat.Restoration.Attempts`](../frontier/Restoration.lean#L614-L620) | [budgets L38](budgets.tex#L38), [restoration L96](restoration.tex#L96) |
| [`Flat.Restoration.Attempts.casesOn`](../frontier/Restoration.lean#L614-L620) | §23 |
| [`Flat.Restoration.Attempts.rec`](../frontier/Restoration.lean#L614-L620) | §23 |
| [`Flat.Restoration.Attempts.recOn`](../frontier/Restoration.lean#L614-L620) | §23 |
| [`Flat.Restoration.Attempts.first`](../frontier/Restoration.lean#L615) | §23 |
| [`Flat.Restoration.Attempts.more`](../frontier/Restoration.lean#L616-L618) | §23 |
| [`Flat.Restoration.Attempts.stop`](../frontier/Restoration.lean#L619-L620) | §23 |
| [`Flat.Restoration.attempts`](../frontier/Restoration.lean#L622-L643) (private) · [statement](../frontier/Restoration.lean#L622-L625) · [proof](../frontier/Restoration.lean#L626-L643) | §23 |
| [`Flat.Restoration.Transfer`](../frontier/Restoration.lean#L648-L652) | §23 |
| [`Flat.Restoration.Transfer.moves`](../frontier/Restoration.lean#L655-L664) · [statement](../frontier/Restoration.lean#L655-L656) · [proof](../frontier/Restoration.lean#L657-L664) | §23 |
| [`Flat.Restoration.Execution.mk`](../frontier/Restoration.lean#L668) | §23 |
| [`Flat.Restoration.Execution`](../frontier/Restoration.lean#L668-L684) | §23 |
| [`Flat.Restoration.Execution.casesOn`](../frontier/Restoration.lean#L668-L684) | §23 |
| [`Flat.Restoration.Execution.rec`](../frontier/Restoration.lean#L668-L684) | §23 |
| [`Flat.Restoration.Execution.recOn`](../frontier/Restoration.lean#L668-L684) | §23 |
| [`Flat.Restoration.Execution.valid`](../frontier/Restoration.lean#L670) | §23 |
| [`Flat.Restoration.Execution.volume`](../frontier/Restoration.lean#L671) | §23 |
| [`Flat.Restoration.Execution.budget`](../frontier/Restoration.lean#L672) | §23 |
| [`Flat.Restoration.Execution.names`](../frontier/Restoration.lean#L673) | §23 |
| [`Flat.Restoration.Execution.words`](../frontier/Restoration.lean#L674) | §23 |
| [`Flat.Restoration.Execution.graph`](../frontier/Restoration.lean#L675) | §23 |
| [`Flat.Restoration.Execution.mask`](../frontier/Restoration.lean#L676) | §23 |
| [`Flat.Restoration.Execution.trace`](../frontier/Restoration.lean#L677) | §23 |
| [`Flat.Restoration.execute`](../frontier/Restoration.lean#L686-L748) · [statement](../frontier/Restoration.lean#L686-L690) · [proof](../frontier/Restoration.lean#L691-L748) | [restoration L20](restoration.tex#L20), [restoration L32](restoration.tex#L32) |
| [`Flat.Restoration.Execution.measured`](../frontier/Restoration.lean#L755-L786) · [statement](../frontier/Restoration.lean#L755-L777) · [proof](../frontier/Restoration.lean#L778-L786) | [restoration L20](restoration.tex#L20), [restoration L32](restoration.tex#L32) |

### [Accumulator](../frontier/Accumulator.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Accumulator.flag`](../frontier/Accumulator.lean#L23) | §23 |
| [`Flat.Accumulator.program`](../frontier/Accumulator.lean#L27-L28) | [accumulator L9](accumulator.tex#L9) |
| [`Flat.Accumulator.fixed`](../frontier/Accumulator.lean#L30-L32) · [statement](../frontier/Accumulator.lean#L30) · [proof](../frontier/Accumulator.lean#L31-L32) | §23 |
| [`Flat.Accumulator.regs`](../frontier/Accumulator.lean#L34) | §23 |
| [`Flat.Accumulator.start`](../frontier/Accumulator.lean#L36) | §23 |
| [`Flat.Accumulator.bounded`](../frontier/Accumulator.lean#L38-L46) · [statement](../frontier/Accumulator.lean#L38-L39) · [proof](../frontier/Accumulator.lean#L40-L46) | §23 |
| [`Flat.Accumulator.skip`](../frontier/Accumulator.lean#L48-L55) · [statement](../frontier/Accumulator.lean#L48-L50) · [proof](../frontier/Accumulator.lean#L51-L55) | §23 |
| [`Flat.Accumulator.request`](../frontier/Accumulator.lean#L57-L62) · [statement](../frontier/Accumulator.lean#L57-L58) · [proof](../frontier/Accumulator.lean#L59-L62) | §23 |
| [`Flat.Accumulator.accept`](../frontier/Accumulator.lean#L64-L73) · [statement](../frontier/Accumulator.lean#L64-L66) · [proof](../frontier/Accumulator.lean#L67-L73) | §23 |
| [`Flat.Accumulator.charge`](../frontier/Accumulator.lean#L79-L80) | §23 |
| [`Flat.Accumulator.charge_le`](../frontier/Accumulator.lean#L82-L95) · [statement](../frontier/Accumulator.lean#L82-L83) · [proof](../frontier/Accumulator.lean#L84-L95) | [accumulator L64](accumulator.tex#L64), [accumulator L70](accumulator.tex#L70) |
| [`Flat.Accumulator.Visit`](../frontier/Accumulator.lean#L100-L119) | [accumulator L9](accumulator.tex#L9) |
| [`Flat.Accumulator.Visit.casesOn`](../frontier/Accumulator.lean#L100-L119) | §23 |
| [`Flat.Accumulator.Visit.rec`](../frontier/Accumulator.lean#L100-L119) | §23 |
| [`Flat.Accumulator.Visit.recOn`](../frontier/Accumulator.lean#L100-L119) | §23 |
| [`Flat.Accumulator.Visit.skip`](../frontier/Accumulator.lean#L103-L106) | §23 |
| [`Flat.Accumulator.Visit.test`](../frontier/Accumulator.lean#L107-L119) | §23 |
| [`Flat.Accumulator.liftCall`](../frontier/Accumulator.lean#L122-L136) (private) · [statement](../frontier/Accumulator.lean#L122-L124) · [proof](../frontier/Accumulator.lean#L125-L136) | §23 |
| [`Flat.Accumulator.Visit.correct`](../frontier/Accumulator.lean#L138-L156) · [statement](../frontier/Accumulator.lean#L138-L140) · [proof](../frontier/Accumulator.lean#L141-L156) | [accumulator L42](accumulator.tex#L42) |
| [`Flat.Accumulator.Trace`](../frontier/Accumulator.lean#L162-L184) | [accumulator L35](accumulator.tex#L35) |
| [`Flat.Accumulator.Trace.casesOn`](../frontier/Accumulator.lean#L162-L184) | §23 |
| [`Flat.Accumulator.Trace.rec`](../frontier/Accumulator.lean#L162-L184) | §23 |
| [`Flat.Accumulator.Trace.recOn`](../frontier/Accumulator.lean#L162-L184) | §23 |
| [`Flat.Accumulator.Trace.visit`](../frontier/Accumulator.lean#L165-L169) | §23 |
| [`Flat.Accumulator.Trace.raise`](../frontier/Accumulator.lean#L170-L174) | §23 |
| [`Flat.Accumulator.Trace.lower`](../frontier/Accumulator.lean#L175-L179) | §23 |
| [`Flat.Accumulator.Trace.seq`](../frontier/Accumulator.lean#L180-L184) | §23 |
| [`Flat.Accumulator.Trace.bypass`](../frontier/Accumulator.lean#L188-L199) · [statement](../frontier/Accumulator.lean#L188-L189) · [proof](../frontier/Accumulator.lean#L190-L199) | [accumulator L24](accumulator.tex#L24), [accumulator L33](accumulator.tex#L33) |
| [`Flat.Accumulator.bill_append`](../frontier/Accumulator.lean#L201-L207) (private) · [statement](../frontier/Accumulator.lean#L201-L204) · [proof](../frontier/Accumulator.lean#L205-L207) | §23 |
| [`Flat.Accumulator.Trace.correct`](../frontier/Accumulator.lean#L209-L223) · [statement](../frontier/Accumulator.lean#L209-L212) · [proof](../frontier/Accumulator.lean#L213-L223) | [accumulator L76](accumulator.tex#L76) |
| [`Flat.Accumulator.liftTrace`](../frontier/Accumulator.lean#L227-L240) · [statement](../frontier/Accumulator.lean#L227-L230) · [proof](../frontier/Accumulator.lean#L231-L240) | [accumulator L51](accumulator.tex#L51) |
| [`Flat.Accumulator.Complete.mk`](../frontier/Accumulator.lean#L245) | §23 |
| [`Flat.Accumulator.Complete`](../frontier/Accumulator.lean#L245-L255) | §23 |
| [`Flat.Accumulator.Complete.casesOn`](../frontier/Accumulator.lean#L245-L255) | §23 |
| [`Flat.Accumulator.Complete.rec`](../frontier/Accumulator.lean#L245-L255) | §23 |
| [`Flat.Accumulator.Complete.recOn`](../frontier/Accumulator.lean#L245-L255) | §23 |
| [`Flat.Accumulator.Complete.trace`](../frontier/Accumulator.lean#L247) | §23 |
| [`Flat.Accumulator.complete_iff`](../frontier/Accumulator.lean#L257-L268) · [statement](../frontier/Accumulator.lean#L257-L260) · [proof](../frontier/Accumulator.lean#L261-L268) | §23 |
| [`Flat.Accumulator.Resume`](../frontier/Accumulator.lean#L270-L276) | §23 |
| [`Flat.Accumulator.resume_iff`](../frontier/Accumulator.lean#L278-L280) · [statement](../frontier/Accumulator.lean#L278-L279) · [proof](../frontier/Accumulator.lean#L280) | [accumulator L24](accumulator.tex#L24), [accumulator L33](accumulator.tex#L33), [restoration L76](restoration.tex#L76) |
| [`Flat.Accumulator.of_resume`](../frontier/Accumulator.lean#L282-L283) · [statement](../frontier/Accumulator.lean#L282-L283) · [proof](../frontier/Accumulator.lean#L283) | §23 |
| [`Flat.Accumulator.Resume.guesses`](../frontier/Accumulator.lean#L285-L286) · [statement](../frontier/Accumulator.lean#L285-L286) · [proof](../frontier/Accumulator.lean#L286) | §23 |
| [`Flat.Accumulator.execute`](../frontier/Accumulator.lean#L288-L295) · [statement](../frontier/Accumulator.lean#L288-L293) · [proof](../frontier/Accumulator.lean#L294-L295) | §23 |
| [`Flat.Accumulator.Resume.measured`](../frontier/Accumulator.lean#L299-L315) · [statement](../frontier/Accumulator.lean#L299-L307) · [proof](../frontier/Accumulator.lean#L308-L315) | [accumulator L64](accumulator.tex#L64), [accumulator L70](accumulator.tex#L70), [ascent L44](ascent.tex#L44), [restoration L113](restoration.tex#L113) |
| [`Flat.Accumulator.fold_first`](../frontier/Accumulator.lean#L320-L334) (private) · [statement](../frontier/Accumulator.lean#L320-L325) · [proof](../frontier/Accumulator.lean#L326-L334) | §23 |
| [`Flat.Accumulator.Trace.first`](../frontier/Accumulator.lean#L336-L339) · [statement](../frontier/Accumulator.lean#L336-L337) · [proof](../frontier/Accumulator.lean#L338-L339) | [accumulator L24](accumulator.tex#L24), [accumulator L33](accumulator.tex#L33) |
| [`Flat.Accumulator.Visit.bounded`](../frontier/Accumulator.lean#L341-L354) · [statement](../frontier/Accumulator.lean#L341-L343) · [proof](../frontier/Accumulator.lean#L344-L354) | §23 |
| [`Flat.Accumulator.Trace.bounded`](../frontier/Accumulator.lean#L357-L369) · [statement](../frontier/Accumulator.lean#L357-L359) · [proof](../frontier/Accumulator.lean#L360-L369) | [accumulator L53](accumulator.tex#L53) |

### [Ascent](../frontier/Ascent.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Ascent.program`](../frontier/Ascent.lean#L26-L30) | [ascent L3](ascent.tex#L3) |
| [`Flat.Ascent.fixed`](../frontier/Ascent.lean#L32-L35) · [statement](../frontier/Ascent.lean#L32) · [proof](../frontier/Ascent.lean#L33-L35) | [ascent L7](ascent.tex#L7) |
| [`Flat.Ascent.slot`](../frontier/Ascent.lean#L37) | §23 |
| [`Flat.Ascent.data`](../frontier/Ascent.lean#L39-L40) | §23 |
| [`Flat.Ascent.pc`](../frontier/Ascent.lean#L42) | §23 |
| [`Flat.Ascent.entry`](../frontier/Ascent.lean#L44) | [ascent L3](ascent.tex#L3) |
| [`Flat.Ascent.eqRegs`](../frontier/Ascent.lean#L46-L48) (private) · [statement](../frontier/Ascent.lean#L46-L47) · [proof](../frontier/Ascent.lean#L48) | §23 |
| [`Flat.Ascent.sub`](../frontier/Ascent.lean#L50-L55) (private) · [statement](../frontier/Ascent.lean#L50-L53) · [proof](../frontier/Ascent.lean#L54-L55) | §23 |
| [`Flat.Ascent.room`](../frontier/Ascent.lean#L57-L66) · [statement](../frontier/Ascent.lean#L57-L58) · [proof](../frontier/Ascent.lean#L59-L66) | §23 |
| [`Flat.Ascent.initial`](../frontier/Ascent.lean#L68-L73) · [statement](../frontier/Ascent.lean#L68-L69) · [proof](../frontier/Ascent.lean#L70-L73) | §23 |
| [`Flat.Ascent.back`](../frontier/Ascent.lean#L75-L91) (private) · [statement](../frontier/Ascent.lean#L75-L76) · [proof](../frontier/Ascent.lean#L77-L91) | §23 |
| [`Flat.Ascent.swap`](../frontier/Ascent.lean#L93-L114) (private) · [statement](../frontier/Ascent.lean#L93-L96) · [proof](../frontier/Ascent.lean#L97-L114) | §23 |
| [`Flat.Ascent.stop`](../frontier/Ascent.lean#L116-L120) (private) · [statement](../frontier/Ascent.lean#L116-L117) · [proof](../frontier/Ascent.lean#L118-L120) | §23 |
| [`Flat.Ascent.visits`](../frontier/Ascent.lean#L126-L129) | [ascent L60](ascent.tex#L60) |
| [`Flat.Ascent.Trace`](../frontier/Ascent.lean#L134-L144) | [ascent L3](ascent.tex#L3) |
| [`Flat.Ascent.Trace.casesOn`](../frontier/Ascent.lean#L134-L144) | §23 |
| [`Flat.Ascent.Trace.rec`](../frontier/Ascent.lean#L134-L144) | §23 |
| [`Flat.Ascent.Trace.recOn`](../frontier/Ascent.lean#L134-L144) | §23 |
| [`Flat.Ascent.Trace.run`](../frontier/Ascent.lean#L136-L137) | §23 |
| [`Flat.Ascent.Trace.port`](../frontier/Ascent.lean#L138-L141) | §23 |
| [`Flat.Ascent.Trace.seq`](../frontier/Ascent.lean#L142-L144) | §23 |
| [`Flat.Ascent.charge`](../frontier/Ascent.lean#L146) | §23 |
| [`Flat.Ascent.indexed_min`](../frontier/Ascent.lean#L148-L156) (private) · [statement](../frontier/Ascent.lean#L148-L149) · [proof](../frontier/Ascent.lean#L150-L156) | §23 |
| [`Flat.Ascent.charge_le`](../frontier/Ascent.lean#L158-L163) · [statement](../frontier/Ascent.lean#L158-L159) · [proof](../frontier/Ascent.lean#L160-L163) | [ascent L71](ascent.tex#L71), [ascent L77](ascent.tex#L77) |
| [`Flat.Ascent.loop`](../frontier/Ascent.lean#L165-L197) (private) · [statement](../frontier/Ascent.lean#L165-L170) · [proof](../frontier/Ascent.lean#L171-L197) | §23 |
| [`Flat.Ascent.Executed.mk`](../frontier/Ascent.lean#L201) | §23 |
| [`Flat.Ascent.Executed`](../frontier/Ascent.lean#L201-L208) | §23 |
| [`Flat.Ascent.Executed.casesOn`](../frontier/Ascent.lean#L201-L208) | §23 |
| [`Flat.Ascent.Executed.rec`](../frontier/Ascent.lean#L201-L208) | §23 |
| [`Flat.Ascent.Executed.recOn`](../frontier/Ascent.lean#L201-L208) | §23 |
| [`Flat.Ascent.Executed.ascent`](../frontier/Ascent.lean#L203) | §23 |
| [`Flat.Ascent.Executed.start`](../frontier/Ascent.lean#L204) | §23 |
| [`Flat.Ascent.Executed.trace`](../frontier/Ascent.lean#L205) | §23 |
| [`Flat.Ascent.execute`](../frontier/Ascent.lean#L210-L226) · [statement](../frontier/Ascent.lean#L210-L212) · [proof](../frontier/Ascent.lean#L213-L226) | [ascent L20](ascent.tex#L20), [ascent L29](ascent.tex#L29), [ascent L71](ascent.tex#L71), [ascent L77](ascent.tex#L77) |
| [`Flat.Ascent.port`](../frontier/Ascent.lean#L231-L252) · [statement](../frontier/Ascent.lean#L231-L245) · [proof](../frontier/Ascent.lean#L246-L252) | [ascent L20](ascent.tex#L20), [ascent L29](ascent.tex#L29), [restoration L113](restoration.tex#L113) |
| [`Flat.Ascent.port_words`](../frontier/Ascent.lean#L254-L276) (private) · [statement](../frontier/Ascent.lean#L254) · [proof](../frontier/Ascent.lean#L255-L276) | §23 |
| [`Flat.Ascent.reply_fit`](../frontier/Ascent.lean#L278-L290) (private) · [statement](../frontier/Ascent.lean#L278-L280) · [proof](../frontier/Ascent.lean#L281-L290) | §23 |
| [`Flat.Ascent.Trace.bounded`](../frontier/Ascent.lean#L292-L299) · [statement](../frontier/Ascent.lean#L292-L293) · [proof](../frontier/Ascent.lean#L294-L299) | [ascent L20](ascent.tex#L20), [ascent L29](ascent.tex#L29) |
| [`Flat.Ascent.Executed.words`](../frontier/Ascent.lean#L301-L305) · [statement](../frontier/Ascent.lean#L301-L302) · [proof](../frontier/Ascent.lean#L303-L305) | §23 |

### [Budgets](../frontier/Budgets.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Budgets.program`](../frontier/Budgets.lean#L21-L23) | [budgets L3](budgets.tex#L3) |
| [`Flat.Budgets.fixed`](../frontier/Budgets.lean#L25-L28) · [statement](../frontier/Budgets.lean#L25) · [proof](../frontier/Budgets.lean#L26-L28) | [budgets L27](budgets.tex#L27) |
| [`Flat.Budgets.regs`](../frontier/Budgets.lean#L30) | §23 |
| [`Flat.Budgets.port`](../frontier/Budgets.lean#L32) | [budgets L3](budgets.tex#L3) |
| [`Flat.Budgets.entry`](../frontier/Budgets.lean#L34) | [budgets L3](budgets.tex#L3) |
| [`Flat.Budgets.retry`](../frontier/Budgets.lean#L39-L57) · [statement](../frontier/Budgets.lean#L39-L40) · [proof](../frontier/Budgets.lean#L41-L57) | [budgets L33](budgets.tex#L33) |
| [`Flat.Budgets.success`](../frontier/Budgets.lean#L59-L64) · [statement](../frontier/Budgets.lean#L59) · [proof](../frontier/Budgets.lean#L60-L64) | [budgets L35](budgets.tex#L35) |
| [`Flat.Budgets.exhausted`](../frontier/Budgets.lean#L66-L74) · [statement](../frontier/Budgets.lean#L66) · [proof](../frontier/Budgets.lean#L67-L74) | [budgets L35](budgets.tex#L35) |
| [`Flat.Budgets.fits`](../frontier/Budgets.lean#L76-L81) · [statement](../frontier/Budgets.lean#L76) · [proof](../frontier/Budgets.lean#L77-L81) | §23 |
| [`Flat.Budgets.bounded`](../frontier/Budgets.lean#L83-L97) · [statement](../frontier/Budgets.lean#L83-L85) · [proof](../frontier/Budgets.lean#L86-L97) | §23 |
| [`Flat.Budgets.allowance`](../frontier/Budgets.lean#L103-L108) | [budgets L81](budgets.tex#L81) |
| [`Flat.Budgets.answer`](../frontier/Budgets.lean#L110) | §23 |
| [`Flat.Budgets.Path`](../frontier/Budgets.lean#L115-L125) | §23 |
| [`Flat.Budgets.Path.casesOn`](../frontier/Budgets.lean#L115-L125) | §23 |
| [`Flat.Budgets.Path.rec`](../frontier/Budgets.lean#L115-L125) | §23 |
| [`Flat.Budgets.Path.recOn`](../frontier/Budgets.lean#L115-L125) | §23 |
| [`Flat.Budgets.Path.call`](../frontier/Budgets.lean#L117-L119) | §23 |
| [`Flat.Budgets.Path.again`](../frontier/Budgets.lean#L120-L122) | §23 |
| [`Flat.Budgets.Path.seq`](../frontier/Budgets.lean#L123-L125) | §23 |
| [`Flat.Budgets.prefixRun`](../frontier/Budgets.lean#L129-L159) · [statement](../frontier/Budgets.lean#L129-L135) · [proof](../frontier/Budgets.lean#L136-L159) | [budgets L25](budgets.tex#L25) |
| [`Flat.Budgets.Complete.mk`](../frontier/Budgets.lean#L165) | §23 |
| [`Flat.Budgets.Complete`](../frontier/Budgets.lean#L165-L173) | §23 |
| [`Flat.Budgets.Complete.casesOn`](../frontier/Budgets.lean#L165-L173) | §23 |
| [`Flat.Budgets.Complete.rec`](../frontier/Budgets.lean#L165-L173) | §23 |
| [`Flat.Budgets.Complete.recOn`](../frontier/Budgets.lean#L165-L173) | §23 |
| [`Flat.Budgets.Complete.trace`](../frontier/Budgets.lean#L167) | §23 |
| [`Flat.Budgets.control`](../frontier/Budgets.lean#L175-L189) · [statement](../frontier/Budgets.lean#L175-L176) · [proof](../frontier/Budgets.lean#L177-L189) | [budgets L14](budgets.tex#L14), [budgets L25](budgets.tex#L25) |
| [`Flat.Budgets.unwind_lower`](../frontier/Budgets.lean#L193-L201) (private) · [statement](../frontier/Budgets.lean#L193-L194) · [proof](../frontier/Budgets.lean#L195-L201) | §23 |
| [`Flat.Budgets.ascent_le`](../frontier/Budgets.lean#L203-L207) · [statement](../frontier/Budgets.lean#L203-L204) · [proof](../frontier/Budgets.lean#L205-L207) | §23 |
| [`Flat.Budgets.allowance_le`](../frontier/Budgets.lean#L209-L221) · [statement](../frontier/Budgets.lean#L209-L210) · [proof](../frontier/Budgets.lean#L211-L221) | [budgets L67](budgets.tex#L67) |
| [`Flat.Budgets.charge`](../frontier/Budgets.lean#L223-L224) | §23 |
| [`Flat.Budgets.charge_le`](../frontier/Budgets.lean#L226-L232) · [statement](../frontier/Budgets.lean#L226-L227) · [proof](../frontier/Budgets.lean#L228-L232) | [budgets L59](budgets.tex#L59), [budgets L67](budgets.tex#L67) |
| [`Flat.Budgets.Execution.mk`](../frontier/Budgets.lean#L236) | §23 |
| [`Flat.Budgets.Execution`](../frontier/Budgets.lean#L236-L241) | §23 |
| [`Flat.Budgets.Execution.casesOn`](../frontier/Budgets.lean#L236-L241) | §23 |
| [`Flat.Budgets.Execution.rec`](../frontier/Budgets.lean#L236-L241) | §23 |
| [`Flat.Budgets.Execution.recOn`](../frontier/Budgets.lean#L236-L241) | §23 |
| [`Flat.Budgets.Execution.toExecution`](../frontier/Budgets.lean#L237-L241) | §23 |
| [`Flat.Budgets.Execution.positive`](../frontier/Budgets.lean#L238) | §23 |
| [`Flat.Budgets.Execution.size`](../frontier/Budgets.lean#L239) | §23 |
| [`Flat.Budgets.Execution.controller`](../frontier/Budgets.lean#L240) | §23 |
| [`Flat.Budgets.lift`](../frontier/Budgets.lean#L243-L249) · [statement](../frontier/Budgets.lean#L243-L244) · [proof](../frontier/Budgets.lean#L245-L249) | [budgets L74](budgets.tex#L74) |
| [`Flat.Budgets.execute`](../frontier/Budgets.lean#L251-L257) · [statement](../frontier/Budgets.lean#L251-L255) · [proof](../frontier/Budgets.lean#L256-L257) | §23 |
| [`Flat.Budgets.Execution.measured`](../frontier/Budgets.lean#L261-L289) · [statement](../frontier/Budgets.lean#L261-L283) · [proof](../frontier/Budgets.lean#L284-L289) | [budgets L74](budgets.tex#L74) |
| [`Flat.Budgets.Trace`](../frontier/Budgets.lean#L295-L305) | §23 |
| [`Flat.Budgets.Trace.casesOn`](../frontier/Budgets.lean#L295-L305) | §23 |
| [`Flat.Budgets.Trace.rec`](../frontier/Budgets.lean#L295-L305) | §23 |
| [`Flat.Budgets.Trace.recOn`](../frontier/Budgets.lean#L295-L305) | §23 |
| [`Flat.Budgets.Trace.call`](../frontier/Budgets.lean#L297-L299) | §23 |
| [`Flat.Budgets.Trace.again`](../frontier/Budgets.lean#L300-L302) | §23 |
| [`Flat.Budgets.Trace.seq`](../frontier/Budgets.lean#L303-L305) | §23 |
| [`Flat.Budgets.entry_bounded`](../frontier/Budgets.lean#L308-L310) · [statement](../frontier/Budgets.lean#L308-L309) · [proof](../frontier/Budgets.lean#L310) | [budgets L54](budgets.tex#L54) |
| [`Flat.Budgets.Trace.bounded`](../frontier/Budgets.lean#L312-L330) · [statement](../frontier/Budgets.lean#L312-L314) · [proof](../frontier/Budgets.lean#L315-L330) | [budgets L55](budgets.tex#L55) |
| [`Flat.Budgets.Path.expand`](../frontier/Budgets.lean#L332-L344) · [statement](../frontier/Budgets.lean#L332-L334) · [proof](../frontier/Budgets.lean#L335-L344) | [budgets L48](budgets.tex#L48) |
| [`Flat.Budgets.Complete.expand`](../frontier/Budgets.lean#L348-L359) · [statement](../frontier/Budgets.lean#L348-L355) · [proof](../frontier/Budgets.lean#L356-L359) | [budgets L14](budgets.tex#L14), [budgets L25](budgets.tex#L25) |
| [`Flat.Budgets.Execution.physical`](../frontier/Budgets.lean#L361-L390) · [statement](../frontier/Budgets.lean#L361-L382) · [proof](../frontier/Budgets.lean#L383-L390) | [budgets L59](budgets.tex#L59), [budgets L67](budgets.tex#L67), [restoration L169](restoration.tex#L169) |

### [Rounds](../frontier/Rounds.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Rounds.program`](../frontier/Rounds.lean#L18-L26) | [rounds L3](rounds.tex#L3) |
| [`Flat.Rounds.fixed`](../frontier/Rounds.lean#L28-L31) · [statement](../frontier/Rounds.lean#L28) · [proof](../frontier/Rounds.lean#L29-L31) | [rounds L23](rounds.tex#L23) |
| [`Flat.Rounds.bank`](../frontier/Rounds.lean#L36) | §23 |
| [`Flat.Rounds.start`](../frontier/Rounds.lean#L38) | §23 |
| [`Flat.Rounds.Segment.mk`](../frontier/Rounds.lean#L41) | §23 |
| [`Flat.Rounds.Segment`](../frontier/Rounds.lean#L41-L43) | §23 |
| [`Flat.Rounds.Segment.casesOn`](../frontier/Rounds.lean#L41-L43) | §23 |
| [`Flat.Rounds.Segment.rec`](../frontier/Rounds.lean#L41-L43) | §23 |
| [`Flat.Rounds.Segment.recOn`](../frontier/Rounds.lean#L41-L43) | §23 |
| [`Flat.Rounds.Segment.init`](../frontier/Rounds.lean#L42) | §23 |
| [`Flat.Rounds.Segment.run`](../frontier/Rounds.lean#L43) | §23 |
| [`Flat.Rounds.Segment.bounded`](../frontier/Rounds.lean#L45-L46) · [statement](../frontier/Rounds.lean#L45-L46) · [proof](../frontier/Rounds.lean#L46) | §23 |
| [`Flat.Rounds.fits`](../frontier/Rounds.lean#L48-L58) · [statement](../frontier/Rounds.lean#L48-L49) · [proof](../frontier/Rounds.lean#L50-L58) | §23 |
| [`Flat.Rounds.zero`](../frontier/Rounds.lean#L60-L65) · [statement](../frontier/Rounds.lean#L60-L61) · [proof](../frontier/Rounds.lean#L62-L65) | §23 |
| [`Flat.Rounds.query`](../frontier/Rounds.lean#L67-L73) · [statement](../frontier/Rounds.lean#L67-L68) · [proof](../frontier/Rounds.lean#L69-L73) | §23 |
| [`Flat.Rounds.fail`](../frontier/Rounds.lean#L75-L79) · [statement](../frontier/Rounds.lean#L75-L76) · [proof](../frontier/Rounds.lean#L77-L79) | §23 |
| [`Flat.Rounds.pair`](../frontier/Rounds.lean#L81-L86) · [statement](../frontier/Rounds.lean#L81-L82) · [proof](../frontier/Rounds.lean#L83-L86) | §23 |
| [`Flat.Rounds.plan`](../frontier/Rounds.lean#L88-L95) · [statement](../frontier/Rounds.lean#L88-L90) · [proof](../frontier/Rounds.lean#L91-L95) | §23 |
| [`Flat.Rounds.retry`](../frontier/Rounds.lean#L97-L110) · [statement](../frontier/Rounds.lean#L97-L98) · [proof](../frontier/Rounds.lean#L99-L110) | §23 |
| [`Flat.Rounds.smaller`](../frontier/Rounds.lean#L112-L122) · [statement](../frontier/Rounds.lean#L112-L114) · [proof](../frontier/Rounds.lean#L115-L122) | §23 |
| [`Flat.Rounds.Trace`](../frontier/Rounds.lean#L130-L162) | [rounds L3](rounds.tex#L3) |
| [`Flat.Rounds.Trace.casesOn`](../frontier/Rounds.lean#L130-L162) | §23 |
| [`Flat.Rounds.Trace.rec`](../frontier/Rounds.lean#L130-L162) | §23 |
| [`Flat.Rounds.Trace.recOn`](../frontier/Rounds.lean#L130-L162) | §23 |
| [`Flat.Rounds.Trace.exhausted`](../frontier/Rounds.lean#L132-L136) | §23 |
| [`Flat.Rounds.Trace.failure`](../frontier/Rounds.lean#L137-L143) | §23 |
| [`Flat.Rounds.Trace.selected`](../frontier/Rounds.lean#L144-L152) | §23 |
| [`Flat.Rounds.Trace.again`](../frontier/Rounds.lean#L153-L162) | §23 |
| [`Flat.Rounds.region_budget`](../frontier/Rounds.lean#L166-L176) · [statement](../frontier/Rounds.lean#L166-L167) · [proof](../frontier/Rounds.lean#L168-L176) | [rounds L35](rounds.tex#L35) |
| [`Flat.Rounds.execute`](../frontier/Rounds.lean#L178-L201) · [statement](../frontier/Rounds.lean#L178-L180) · [proof](../frontier/Rounds.lean#L181-L201) | [rounds L12](rounds.tex#L12), [rounds L21](rounds.tex#L21) |
| [`Flat.Rounds.Trace.correct`](../frontier/Rounds.lean#L204-L221) · [statement](../frontier/Rounds.lean#L204-L205) · [proof](../frontier/Rounds.lean#L206-L221) | [rounds L12](rounds.tex#L12), [rounds L21](rounds.tex#L21) |
| [`Flat.Rounds.Trace.exit`](../frontier/Rounds.lean#L223-L231) · [statement](../frontier/Rounds.lean#L223-L226) · [proof](../frontier/Rounds.lean#L227-L231) | [rounds L12](rounds.tex#L12), [rounds L21](rounds.tex#L21) |
| [`Flat.Rounds.charge`](../frontier/Rounds.lean#L235-L237) | §23 |
| [`Flat.Rounds.charge_le`](../frontier/Rounds.lean#L239-L254) · [statement](../frontier/Rounds.lean#L239-L240) · [proof](../frontier/Rounds.lean#L241-L254) | [rounds L51](rounds.tex#L51), [rounds L58](rounds.tex#L58) |
| [`Flat.Rounds.Started.mk`](../frontier/Rounds.lean#L259) | §23 |
| [`Flat.Rounds.Started`](../frontier/Rounds.lean#L259-L265) | §23 |
| [`Flat.Rounds.Started.casesOn`](../frontier/Rounds.lean#L259-L265) | §23 |
| [`Flat.Rounds.Started.rec`](../frontier/Rounds.lean#L259-L265) | §23 |
| [`Flat.Rounds.Started.recOn`](../frontier/Rounds.lean#L259-L265) | §23 |
| [`Flat.Rounds.Started.toStarted`](../frontier/Rounds.lean#L260-L265) | §23 |
| [`Flat.Rounds.Started.continuation`](../frontier/Rounds.lean#L261) | §23 |
| [`Flat.Rounds.counter_fits`](../frontier/Rounds.lean#L268-L272) · [statement](../frontier/Rounds.lean#L268) · [proof](../frontier/Rounds.lean#L269-L272) | [rounds L60](rounds.tex#L60) |
| [`Flat.Rounds.lift`](../frontier/Rounds.lean#L274-L282) · [statement](../frontier/Rounds.lean#L274-L275) · [proof](../frontier/Rounds.lean#L276-L282) | [rounds L51](rounds.tex#L51), [rounds L58](rounds.tex#L58) |
| [`Flat.Rounds.Started.result`](../frontier/Rounds.lean#L284-L291) · [statement](../frontier/Rounds.lean#L284-L288) · [proof](../frontier/Rounds.lean#L289-L291) | [rounds L51](rounds.tex#L51), [rounds L58](rounds.tex#L58) |

### [Gates](../frontier/Gates.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Gates.Gate`](../frontier/Gates.lean#L15-L17) | §23 |
| [`Flat.Gates.Gate.casesOn`](../frontier/Gates.lean#L15-L17) | §23 |
| [`Flat.Gates.Gate.ctorElim`](../frontier/Gates.lean#L15-L17) | §23 |
| [`Flat.Gates.Gate.noConfusion`](../frontier/Gates.lean#L15-L17) | §23 |
| [`Flat.Gates.Gate.rec`](../frontier/Gates.lean#L15-L17) | §23 |
| [`Flat.Gates.Gate.recOn`](../frontier/Gates.lean#L15-L17) | §23 |
| [`Flat.Gates.Gate.boundary`](../frontier/Gates.lean#L16) | §23 |
| [`Flat.Gates.Gate.boundary.elim`](../frontier/Gates.lean#L16) | §23 |
| [`Flat.Gates.Gate.diff`](../frontier/Gates.lean#L16) | §23 |
| [`Flat.Gates.Gate.diff.elim`](../frontier/Gates.lean#L16) | §23 |
| [`Flat.Gates.Gate.inter`](../frontier/Gates.lean#L16) | §23 |
| [`Flat.Gates.Gate.inter.elim`](../frontier/Gates.lean#L16) | §23 |
| [`Flat.Gates.Gate.union`](../frontier/Gates.lean#L16) | §23 |
| [`Flat.Gates.Gate.union.elim`](../frontier/Gates.lean#L16) | §23 |
| [`Flat.Gates.instDecidableEqGate`](../frontier/Gates.lean#L17) | §23 |
| [`Flat.Gates.Gate.bin`](../frontier/Gates.lean#L19-L22) | §23 |
| [`Flat.Gates.Gate.bit`](../frontier/Gates.lean#L24-L27) | §23 |
| [`Flat.Gates.Gate.old`](../frontier/Gates.lean#L29-L31) | §23 |
| [`Flat.Gates.program`](../frontier/Gates.lean#L33-L38) | [gates L3](gates.tex#L3) |
| [`Flat.Gates.fixed`](../frontier/Gates.lean#L40-L43) · [statement](../frontier/Gates.lean#L40-L41) · [proof](../frontier/Gates.lean#L42-L43) | [gates L8](gates.tex#L8) |
| [`Flat.Gates.Bank.mk`](../frontier/Gates.lean#L45) | §23 |
| [`Flat.Gates.Bank.mk.noConfusion`](../frontier/Gates.lean#L45) | §23 |
| [`Flat.Gates.Bank`](../frontier/Gates.lean#L45-L56) | §23 |
| [`Flat.Gates.Bank.casesOn`](../frontier/Gates.lean#L45-L56) | §23 |
| [`Flat.Gates.Bank.noConfusion`](../frontier/Gates.lean#L45-L56) | §23 |
| [`Flat.Gates.Bank.rec`](../frontier/Gates.lean#L45-L56) | §23 |
| [`Flat.Gates.Bank.recOn`](../frontier/Gates.lean#L45-L56) | §23 |
| [`Flat.Gates.Bank.mem`](../frontier/Gates.lean#L46) | §23 |
| [`Flat.Gates.Bank.i`](../frontier/Gates.lean#L47) | §23 |
| [`Flat.Gates.Bank.e`](../frontier/Gates.lean#L48) | §23 |
| [`Flat.Gates.Bank.a`](../frontier/Gates.lean#L49) | §23 |
| [`Flat.Gates.Bank.b`](../frontier/Gates.lean#L50) | §23 |
| [`Flat.Gates.Bank.c`](../frontier/Gates.lean#L51) | §23 |
| [`Flat.Gates.Bank.u`](../frontier/Gates.lean#L52) | §23 |
| [`Flat.Gates.Bank.v`](../frontier/Gates.lean#L53) | §23 |
| [`Flat.Gates.Bank.r`](../frontier/Gates.lean#L54) | §23 |
| [`Flat.Gates.Bank.p`](../frontier/Gates.lean#L55) | §23 |
| [`Flat.Gates.Bank.z`](../frontier/Gates.lean#L56) | §23 |
| [`Flat.Gates.Bank.data`](../frontier/Gates.lean#L58-L59) | §23 |
| [`Flat.Gates.Bank.put`](../frontier/Gates.lean#L61-L69) (private) | §23 |
| [`Flat.Gates.Bank.set`](../frontier/Gates.lean#L71-L76) (private) · [statement](../frontier/Gates.lean#L71-L72) · [proof](../frontier/Gates.lean#L73-L76) | §23 |
| [`Flat.Gates.Run`](../frontier/Gates.lean#L78-L79) | §23 |
| [`Flat.Gates.load`](../frontier/Gates.lean#L83-L88) (private) · [statement](../frontier/Gates.lean#L83-L85) · [proof](../frontier/Gates.lean#L86-L88) | §23 |
| [`Flat.Gates.alu`](../frontier/Gates.lean#L90-L96) (private) · [statement](../frontier/Gates.lean#L90-L94) · [proof](../frontier/Gates.lean#L95-L96) | §23 |
| [`Flat.Gates.prior`](../frontier/Gates.lean#L98) | §23 |
| [`Flat.Gates.old`](../frontier/Gates.lean#L100-L107) (private) · [statement](../frontier/Gates.lean#L100-L101) · [proof](../frontier/Gates.lean#L102-L107) | §23 |
| [`Flat.Gates.save`](../frontier/Gates.lean#L109-L113) (private) · [statement](../frontier/Gates.lean#L109-L111) · [proof](../frontier/Gates.lean#L112-L113) | §23 |
| [`Flat.Gates.eval`](../frontier/Gates.lean#L115-L116) (private) · [statement](../frontier/Gates.lean#L115-L116) · [proof](../frontier/Gates.lean#L116) | [gates L47](gates.tex#L47) |
| [`Flat.Gates.merge`](../frontier/Gates.lean#L118-L119) (private) · [statement](../frontier/Gates.lean#L118-L119) · [proof](../frontier/Gates.lean#L119) | §23 |
| [`Flat.Gates.small`](../frontier/Gates.lean#L121-L122) (private) · [statement](../frontier/Gates.lean#L121) · [proof](../frontier/Gates.lean#L122) | §23 |
| [`Flat.Gates.next`](../frontier/Gates.lean#L126-L127) | §23 |
| [`Flat.Gates.tick`](../frontier/Gates.lean#L129-L161) (private) · [statement](../frontier/Gates.lean#L129-L134) · [proof](../frontier/Gates.lean#L135-L161) | [gates L39](gates.tex#L39) |
| [`Flat.Gates.write`](../frontier/Gates.lean#L165-L166) | §23 |
| [`Flat.Gates.scan`](../frontier/Gates.lean#L168-L214) (private) · [statement](../frontier/Gates.lean#L168-L174) · [proof](../frontier/Gates.lean#L175-L214) | [gates L37](gates.tex#L37) |
| [`Flat.Gates.pairs`](../frontier/Gates.lean#L218-L219) | [gates L3](gates.tex#L3) |
| [`Flat.Gates.cursor`](../frontier/Gates.lean#L221-L222) | §23 |
| [`Flat.Gates.value`](../frontier/Gates.lean#L224-L225) | §23 |
| [`Flat.Gates.boundary`](../frontier/Gates.lean#L227-L235) · [statement](../frontier/Gates.lean#L227-L228) · [proof](../frontier/Gates.lean#L229-L235) | [gates L63](gates.tex#L63), [gates L70](gates.tex#L70) |
| [`Flat.Gates.diagonal`](../frontier/Gates.lean#L237-L251) · [statement](../frontier/Gates.lean#L237-L238) · [proof](../frontier/Gates.lean#L239-L251) | [gates L63](gates.tex#L63), [gates L70](gates.tex#L70) |
| [`Flat.Gates.entry`](../frontier/Gates.lean#L253-L255) | [gates L3](gates.tex#L3) |
| [`Flat.Gates.cost`](../frontier/Gates.lean#L257) | §23 |
| [`Flat.Gates.Applied.mk`](../frontier/Gates.lean#L259) | §23 |
| [`Flat.Gates.Applied`](../frontier/Gates.lean#L259-L267) | §23 |
| [`Flat.Gates.Applied.casesOn`](../frontier/Gates.lean#L259-L267) | §23 |
| [`Flat.Gates.Applied.rec`](../frontier/Gates.lean#L259-L267) | §23 |
| [`Flat.Gates.Applied.recOn`](../frontier/Gates.lean#L259-L267) | §23 |
| [`Flat.Gates.Applied.input`](../frontier/Gates.lean#L261) | §23 |
| [`Flat.Gates.Applied.start`](../frontier/Gates.lean#L262) | §23 |
| [`Flat.Gates.Applied.trace`](../frontier/Gates.lean#L263) | §23 |
| [`Flat.Gates.Applied.output`](../frontier/Gates.lean#L265) | §23 |
| [`Flat.Gates.Applied.frame`](../frontier/Gates.lean#L266) | §23 |
| [`Flat.Gates.Applied.words`](../frontier/Gates.lean#L267) | §23 |
| [`Flat.Gates.execute`](../frontier/Gates.lean#L269-L301) · [statement](../frontier/Gates.lean#L269-L273) · [proof](../frontier/Gates.lean#L274-L301) | [gates L19](gates.tex#L19), [gates L37](gates.tex#L37) |
| [`Flat.Gates.Applied.halt`](../frontier/Gates.lean#L303-L306) · [statement](../frontier/Gates.lean#L303-L304) · [proof](../frontier/Gates.lean#L305-L306) | [gates L19](gates.tex#L19), [gates L37](gates.tex#L37) |

### [RegionStage](../frontier/RegionStage.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.RegionStage.base`](../frontier/RegionStage.lean#L15) | §23 |
| [`Flat.RegionStage.Trace`](../frontier/RegionStage.lean#L17-L25) | [regionbanks L3](regionbanks.tex#L3) |
| [`Flat.RegionStage.Trace.casesOn`](../frontier/RegionStage.lean#L17-L25) | §23 |
| [`Flat.RegionStage.Trace.rec`](../frontier/RegionStage.lean#L17-L25) | §23 |
| [`Flat.RegionStage.Trace.recOn`](../frontier/RegionStage.lean#L17-L25) | §23 |
| [`Flat.RegionStage.Trace.send`](../frontier/RegionStage.lean#L18-L19) | §23 |
| [`Flat.RegionStage.Trace.gate`](../frontier/RegionStage.lean#L20-L23) | §23 |
| [`Flat.RegionStage.Trace.seq`](../frontier/RegionStage.lean#L24-L25) | §23 |
| [`Flat.RegionStage.Stage.mk`](../frontier/RegionStage.lean#L27) | §23 |
| [`Flat.RegionStage.Stage`](../frontier/RegionStage.lean#L27-L34) | §23 |
| [`Flat.RegionStage.Stage.casesOn`](../frontier/RegionStage.lean#L27-L34) | §23 |
| [`Flat.RegionStage.Stage.rec`](../frontier/RegionStage.lean#L27-L34) | §23 |
| [`Flat.RegionStage.Stage.recOn`](../frontier/RegionStage.lean#L27-L34) | §23 |
| [`Flat.RegionStage.Stage.words`](../frontier/RegionStage.lean#L29) | §23 |
| [`Flat.RegionStage.Stage.graph`](../frontier/RegionStage.lean#L30) | §23 |
| [`Flat.RegionStage.Stage.keep`](../frontier/RegionStage.lean#L31) | §23 |
| [`Flat.RegionStage.Stage.trace`](../frontier/RegionStage.lean#L32) | §23 |
| [`Flat.RegionStage.Stage.output`](../frontier/RegionStage.lean#L33) | §23 |
| [`Flat.RegionStage.Stage.frame`](../frontier/RegionStage.lean#L34) | §23 |
| [`Flat.RegionStage.lower`](../frontier/RegionStage.lean#L37-L40) · [statement](../frontier/RegionStage.lean#L37) · [proof](../frontier/RegionStage.lean#L38-L40) | §23 |
| [`Flat.RegionStage.Stage.carry`](../frontier/RegionStage.lean#L42-L44) · [statement](../frontier/RegionStage.lean#L42-L43) · [proof](../frontier/RegionStage.lean#L44) | [regionbanks L40](regionbanks.tex#L40) |
| [`Flat.RegionStage.send`](../frontier/RegionStage.lean#L46-L51) · [statement](../frontier/RegionStage.lean#L46-L48) · [proof](../frontier/RegionStage.lean#L49-L51) | [regionbanks L33](regionbanks.tex#L33) |
| [`Flat.RegionStage.applyGate`](../frontier/RegionStage.lean#L53-L80) · [statement](../frontier/RegionStage.lean#L53-L58) · [proof](../frontier/RegionStage.lean#L59-L80) | [regionbanks L12](regionbanks.tex#L12), [regionbanks L31](regionbanks.tex#L31) |

### [RegionBanks](../frontier/RegionBanks.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.RegionBanks.charge`](../frontier/RegionBanks.lean#L16) | §23 |
| [`Flat.RegionBanks.cut`](../frontier/RegionBanks.lean#L18) | §23 |
| [`Flat.RegionBanks.Computed.mk`](../frontier/RegionBanks.lean#L20) | §23 |
| [`Flat.RegionBanks.Computed`](../frontier/RegionBanks.lean#L20-L39) | [regionbanks L3](regionbanks.tex#L3) |
| [`Flat.RegionBanks.Computed.casesOn`](../frontier/RegionBanks.lean#L20-L39) | §23 |
| [`Flat.RegionBanks.Computed.rec`](../frontier/RegionBanks.lean#L20-L39) | §23 |
| [`Flat.RegionBanks.Computed.recOn`](../frontier/RegionBanks.lean#L20-L39) | §23 |
| [`Flat.RegionBanks.Computed.words`](../frontier/RegionBanks.lean#L22) | §23 |
| [`Flat.RegionBanks.Computed.graph`](../frontier/RegionBanks.lean#L23) | §23 |
| [`Flat.RegionBanks.Computed.keep`](../frontier/RegionBanks.lean#L24) | §23 |
| [`Flat.RegionBanks.Computed.time`](../frontier/RegionBanks.lean#L25) | §23 |
| [`Flat.RegionBanks.Computed.trace`](../frontier/RegionBanks.lean#L26) | §23 |
| [`Flat.RegionBanks.Computed.inputs`](../frontier/RegionBanks.lean#L27) | §23 |
| [`Flat.RegionBanks.Computed.result`](../frontier/RegionBanks.lean#L28) | §23 |
| [`Flat.RegionBanks.equalities`](../frontier/RegionBanks.lean#L42-L49) (private) · [statement](../frontier/RegionBanks.lean#L42-L47) · [proof](../frontier/RegionBanks.lean#L48-L49) | [regionbanks L31](regionbanks.tex#L31) |
| [`Flat.RegionBanks.execute`](../frontier/RegionBanks.lean#L52-L232) · [statement](../frontier/RegionBanks.lean#L52-L54) · [proof](../frontier/RegionBanks.lean#L55-L232) | [regionbanks L12](regionbanks.tex#L12), [regionbanks L31](regionbanks.tex#L31), [regions L64](regions.tex#L64) |

### [RegionTest](../frontier/RegionTest.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.RegionTest.program`](../frontier/RegionTest.lean#L22-L23) | [regiontest L3](regiontest.tex#L3) |
| [`Flat.RegionTest.entry`](../frontier/RegionTest.lean#L25) | §23 |
| [`Flat.RegionTest.fixed`](../frontier/RegionTest.lean#L27-L29) · [statement](../frontier/RegionTest.lean#L27) · [proof](../frontier/RegionTest.lean#L28-L29) | §23 |
| [`Flat.RegionTest.decode`](../frontier/RegionTest.lean#L31-L46) · [statement](../frontier/RegionTest.lean#L31-L32) · [proof](../frontier/RegionTest.lean#L33-L46) | [regiontest L45](regiontest.tex#L45) |
| [`Flat.RegionTest.word`](../frontier/RegionTest.lean#L50-L51) | §23 |
| [`Flat.RegionTest.agrees`](../frontier/RegionTest.lean#L53-L58) · [statement](../frontier/RegionTest.lean#L53-L54) · [proof](../frontier/RegionTest.lean#L55-L58) | [regiontest L13](regiontest.tex#L13), [regiontest L21](regiontest.tex#L21) |
| [`Flat.RegionTest.halt`](../frontier/RegionTest.lean#L60-L63) · [statement](../frontier/RegionTest.lean#L60-L61) · [proof](../frontier/RegionTest.lean#L62-L63) | [regiontest L13](regiontest.tex#L13), [regiontest L21](regiontest.tex#L21) |
| [`Flat.RegionTest.word_le`](../frontier/RegionTest.lean#L65-L70) · [statement](../frontier/RegionTest.lean#L65-L66) · [proof](../frontier/RegionTest.lean#L67-L70) | §23 |
| [`Flat.RegionTest.sizes`](../frontier/RegionTest.lean#L73-L77) · [statement](../frontier/RegionTest.lean#L73-L75) · [proof](../frontier/RegionTest.lean#L76-L77) | [regiontest L34](regiontest.tex#L34) |
| [`Flat.RegionTest.copyTime`](../frontier/RegionTest.lean#L79) | §23 |
| [`Flat.RegionTest.charge`](../frontier/RegionTest.lean#L81-L83) | §23 |
| [`Flat.RegionTest.charge_detail`](../frontier/RegionTest.lean#L85-L90) · [statement](../frontier/RegionTest.lean#L85-L86) · [proof](../frontier/RegionTest.lean#L87-L90) | [regiontest L50](regiontest.tex#L50), [regiontest L56](regiontest.tex#L56) |
| [`Flat.RegionTest.lower`](../frontier/RegionTest.lean#L92-L98) · [statement](../frontier/RegionTest.lean#L92-L93) · [proof](../frontier/RegionTest.lean#L94-L98) | [regiontest L66](regiontest.tex#L66) |
| [`Flat.RegionTest.charge_le`](../frontier/RegionTest.lean#L100-L104) · [statement](../frontier/RegionTest.lean#L100-L101) · [proof](../frontier/RegionTest.lean#L102-L104) | [regions L89](regions.tex#L89), [regiontest L50](regiontest.tex#L50), [regiontest L56](regiontest.tex#L56) |
| [`Flat.RegionTest.Computed.mk`](../frontier/RegionTest.lean#L108) | §23 |
| [`Flat.RegionTest.Computed`](../frontier/RegionTest.lean#L108-L122) | [regiontest L3](regiontest.tex#L3) |
| [`Flat.RegionTest.Computed.casesOn`](../frontier/RegionTest.lean#L108-L122) | §23 |
| [`Flat.RegionTest.Computed.rec`](../frontier/RegionTest.lean#L108-L122) | §23 |
| [`Flat.RegionTest.Computed.recOn`](../frontier/RegionTest.lean#L108-L122) | §23 |
| [`Flat.RegionTest.Computed.words`](../frontier/RegionTest.lean#L109) | §23 |
| [`Flat.RegionTest.Computed.keep`](../frontier/RegionTest.lean#L110) | §23 |
| [`Flat.RegionTest.Computed.graph`](../frontier/RegionTest.lean#L111) | §23 |
| [`Flat.RegionTest.Computed.trace`](../frontier/RegionTest.lean#L112) | §23 |
| [`Flat.RegionTest.Computed.bounded`](../frontier/RegionTest.lean#L120) | §23 |
| [`Flat.RegionTest.Computed.halt`](../frontier/RegionTest.lean#L121) | §23 |
| [`Flat.RegionTest.execute`](../frontier/RegionTest.lean#L124-L179) · [statement](../frontier/RegionTest.lean#L124-L126) · [proof](../frontier/RegionTest.lean#L127-L179) | [regions L65](regions.tex#L65), [regiontest L13](regiontest.tex#L13), [regiontest L21](regiontest.tex#L21) |
| [`Flat.RegionTest.Computed.measured`](../frontier/RegionTest.lean#L184-L216) · [statement](../frontier/RegionTest.lean#L184-L208) · [proof](../frontier/RegionTest.lean#L209-L216) | [regiontest L50](regiontest.tex#L50), [regiontest L56](regiontest.tex#L56) |

### [Regions](../frontier/Regions.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Regions.program`](../frontier/Regions.lean#L21-L24) | §23 |
| [`Flat.Regions.fixed`](../frontier/Regions.lean#L26-L29) · [statement](../frontier/Regions.lean#L26) · [proof](../frontier/Regions.lean#L27-L29) | [regions L35](regions.tex#L35) |
| [`Flat.Regions.Choice.mk`](../frontier/Regions.lean#L31) | §23 |
| [`Flat.Regions.Choice.mk.noConfusion`](../frontier/Regions.lean#L31) | §23 |
| [`Flat.Regions.Choice`](../frontier/Regions.lean#L31-L34) | §23 |
| [`Flat.Regions.Choice.casesOn`](../frontier/Regions.lean#L31-L34) | §23 |
| [`Flat.Regions.Choice.noConfusion`](../frontier/Regions.lean#L31-L34) | §23 |
| [`Flat.Regions.Choice.rec`](../frontier/Regions.lean#L31-L34) | §23 |
| [`Flat.Regions.Choice.recOn`](../frontier/Regions.lean#L31-L34) | §23 |
| [`Flat.Regions.Choice.side`](../frontier/Regions.lean#L32) | §23 |
| [`Flat.Regions.Choice.budget`](../frontier/Regions.lean#L33) | §23 |
| [`Flat.Regions.Choice.keep`](../frontier/Regions.lean#L34) | §23 |
| [`Flat.Regions.choose`](../frontier/Regions.lean#L36-L39) | §23 |
| [`Flat.Regions.regs`](../frontier/Regions.lean#L41-L42) | §23 |
| [`Flat.Regions.entry`](../frontier/Regions.lean#L44-L45) | §23 |
| [`Flat.Regions.skip`](../frontier/Regions.lean#L48-L53) (private) · [statement](../frontier/Regions.lean#L48-L50) · [proof](../frontier/Regions.lean#L51-L53) | §23 |
| [`Flat.Regions.test`](../frontier/Regions.lean#L55-L60) (private) · [statement](../frontier/Regions.lean#L55-L57) · [proof](../frontier/Regions.lean#L58-L60) | §23 |
| [`Flat.Regions.shrink`](../frontier/Regions.lean#L62-L79) (private) · [statement](../frontier/Regions.lean#L62-L64) · [proof](../frontier/Regions.lean#L65-L79) | [regions L33](regions.tex#L33) |
| [`Flat.Regions.Selected.mk`](../frontier/Regions.lean#L81) | §23 |
| [`Flat.Regions.Selected`](../frontier/Regions.lean#L81-L85) | §23 |
| [`Flat.Regions.Selected.casesOn`](../frontier/Regions.lean#L81-L85) | §23 |
| [`Flat.Regions.Selected.rec`](../frontier/Regions.lean#L81-L85) | §23 |
| [`Flat.Regions.Selected.recOn`](../frontier/Regions.lean#L81-L85) | §23 |
| [`Flat.Regions.Selected.trace`](../frontier/Regions.lean#L82) | §23 |
| [`Flat.Regions.select`](../frontier/Regions.lean#L87-L119) · [statement](../frontier/Regions.lean#L87) · [proof](../frontier/Regions.lean#L88-L119) | [regions L23](regions.tex#L23), [regions L33](regions.tex#L33) |
| [`Flat.Regions.Selected.halt`](../frontier/Regions.lean#L121-L124) · [statement](../frontier/Regions.lean#L121-L122) · [proof](../frontier/Regions.lean#L123-L124) | [regions L23](regions.tex#L23), [regions L33](regions.tex#L33) |
| [`Flat.Regions.bounded`](../frontier/Regions.lean#L126-L141) · [statement](../frontier/Regions.lean#L126-L127) · [proof](../frontier/Regions.lean#L128-L141) | [regions L48](regions.tex#L48) |
| [`Flat.Regions.Masks.mk`](../frontier/Regions.lean#L147) | §23 |
| [`Flat.Regions.Masks.mk.noConfusion`](../frontier/Regions.lean#L147) | §23 |
| [`Flat.Regions.Masks`](../frontier/Regions.lean#L147-L153) | §23 |
| [`Flat.Regions.Masks.casesOn`](../frontier/Regions.lean#L147-L153) | §23 |
| [`Flat.Regions.Masks.noConfusion`](../frontier/Regions.lean#L147-L153) | §23 |
| [`Flat.Regions.Masks.rec`](../frontier/Regions.lean#L147-L153) | §23 |
| [`Flat.Regions.Masks.recOn`](../frontier/Regions.lean#L147-L153) | §23 |
| [`Flat.Regions.Masks.nextS`](../frontier/Regions.lean#L148) | §23 |
| [`Flat.Regions.Masks.nextB`](../frontier/Regions.lean#L149) | §23 |
| [`Flat.Regions.Masks.left`](../frontier/Regions.lean#L150) | §23 |
| [`Flat.Regions.Masks.right`](../frontier/Regions.lean#L151) | §23 |
| [`Flat.Regions.Masks.restL`](../frontier/Regions.lean#L152) | §23 |
| [`Flat.Regions.Masks.restR`](../frontier/Regions.lean#L153) | §23 |
| [`Flat.Regions.decode`](../frontier/Regions.lean#L155-L160) | [regions L3](regions.tex#L3) |
| [`Flat.Regions.decode_choose`](../frontier/Regions.lean#L162-L171) · [statement](../frontier/Regions.lean#L162-L166) · [proof](../frontier/Regions.lean#L167-L171) | [regions L81](regions.tex#L81) |
| [`Flat.Regions.masks`](../frontier/Regions.lean#L176-L179) | [regions L3](regions.tex#L3) |
| [`Flat.Regions.choice`](../frontier/Regions.lean#L183-L185) | §23 |
| [`Flat.Regions.agreement`](../frontier/Regions.lean#L187-L194) · [statement](../frontier/Regions.lean#L187-L189) · [proof](../frontier/Regions.lean#L190-L194) | [regionrounds L31](regionrounds.tex#L31), [regions L63](regions.tex#L63) |
| [`Flat.Regions.prepareTime`](../frontier/Regions.lean#L196-L197) | §23 |
| [`Flat.Regions.testTime`](../frontier/Regions.lean#L199-L201) | §23 |
| [`Flat.Regions.time_eq`](../frontier/Regions.lean#L203-L209) · [statement](../frontier/Regions.lean#L203-L205) · [proof](../frontier/Regions.lean#L206-L209) | [regions L87](regions.tex#L87) |
| [`Flat.Regions.charge`](../frontier/Regions.lean#L213-L214) | §23 |
| [`Flat.Regions.charge_le`](../frontier/Regions.lean#L216-L219) · [statement](../frontier/Regions.lean#L216-L217) · [proof](../frontier/Regions.lean#L218-L219) | [regions L52](regions.tex#L52), [regions L63](regions.tex#L63) |
| [`Flat.Regions.Tested.mk`](../frontier/Regions.lean#L225) | §23 |
| [`Flat.Regions.Tested`](../frontier/Regions.lean#L225-L229) | [regions L69](regions.tex#L69) |
| [`Flat.Regions.Tested.casesOn`](../frontier/Regions.lean#L225-L229) | §23 |
| [`Flat.Regions.Tested.rec`](../frontier/Regions.lean#L225-L229) | §23 |
| [`Flat.Regions.Tested.recOn`](../frontier/Regions.lean#L225-L229) | §23 |
| [`Flat.Regions.Tested.computed`](../frontier/Regions.lean#L227) | §23 |
| [`Flat.Regions.Tested.result`](../frontier/Regions.lean#L228) | §23 |
| [`Flat.Regions.components`](../frontier/Regions.lean#L232-L234) | §23 |
| [`Flat.Regions.Computed.mk`](../frontier/Regions.lean#L236) | §23 |
| [`Flat.Regions.Computed`](../frontier/Regions.lean#L236-L254) | §23 |
| [`Flat.Regions.Computed.casesOn`](../frontier/Regions.lean#L236-L254) | §23 |
| [`Flat.Regions.Computed.rec`](../frontier/Regions.lean#L236-L254) | §23 |
| [`Flat.Regions.Computed.recOn`](../frontier/Regions.lean#L236-L254) | §23 |
| [`Flat.Regions.Computed.words`](../frontier/Regions.lean#L238) | §23 |
| [`Flat.Regions.Computed.keep`](../frontier/Regions.lean#L239) | §23 |
| [`Flat.Regions.Computed.graph`](../frontier/Regions.lean#L240) | §23 |
| [`Flat.Regions.Computed.trace`](../frontier/Regions.lean#L241) | §23 |
| [`Flat.Regions.Computed.halt`](../frontier/Regions.lean#L249) | §23 |
| [`Flat.Regions.Computed.time`](../frontier/Regions.lean#L254) | §23 |
| [`Flat.Regions.execute`](../frontier/Regions.lean#L256-L282) · [statement](../frontier/Regions.lean#L256-L258) · [proof](../frontier/Regions.lean#L259-L282) | [regions L52](regions.tex#L52), [regions L63](regions.tex#L63) |

### [RegionRounds](../frontier/RegionRounds.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.RegionRounds.decoder`](../frontier/RegionRounds.lean#L27-L28) | §23 |
| [`Flat.RegionRounds.fixed`](../frontier/RegionRounds.lean#L30-L33) · [statement](../frontier/RegionRounds.lean#L30) · [proof](../frontier/RegionRounds.lean#L31-L33) | §23 |
| [`Flat.RegionRounds.response`](../frontier/RegionRounds.lean#L35-L37) | §23 |
| [`Flat.RegionRounds.returnPC`](../frontier/RegionRounds.lean#L39) | §23 |
| [`Flat.RegionRounds.Reply.mk`](../frontier/RegionRounds.lean#L41) | §23 |
| [`Flat.RegionRounds.Reply`](../frontier/RegionRounds.lean#L41-L46) | §23 |
| [`Flat.RegionRounds.Reply.casesOn`](../frontier/RegionRounds.lean#L41-L46) | §23 |
| [`Flat.RegionRounds.Reply.rec`](../frontier/RegionRounds.lean#L41-L46) | §23 |
| [`Flat.RegionRounds.Reply.recOn`](../frontier/RegionRounds.lean#L41-L46) | §23 |
| [`Flat.RegionRounds.Reply.init`](../frontier/RegionRounds.lean#L43) | §23 |
| [`Flat.RegionRounds.Reply.run`](../frontier/RegionRounds.lean#L44) | §23 |
| [`Flat.RegionRounds.Reply.halt`](../frontier/RegionRounds.lean#L46) | §23 |
| [`Flat.RegionRounds.decode`](../frontier/RegionRounds.lean#L49-L94) (private) · [statement](../frontier/RegionRounds.lean#L49-L53) · [proof](../frontier/RegionRounds.lean#L54-L94) | §23 |
| [`Flat.RegionRounds.decision`](../frontier/RegionRounds.lean#L97-L99) (private) · [statement](../frontier/RegionRounds.lean#L97-L98) · [proof](../frontier/RegionRounds.lean#L99) | §23 |
| [`Flat.RegionRounds.handoff`](../frontier/RegionRounds.lean#L101-L117) · [statement](../frontier/RegionRounds.lean#L101-L104) · [proof](../frontier/RegionRounds.lean#L105-L117) | [regionrounds L13](regionrounds.tex#L13), [regionrounds L20](regionrounds.tex#L20) |
| [`Flat.RegionRounds.tested`](../frontier/RegionRounds.lean#L120-L123) (private) · [statement](../frontier/RegionRounds.lean#L120-L121) · [proof](../frontier/RegionRounds.lean#L122-L123) | §23 |
| [`Flat.RegionRounds.selector`](../frontier/RegionRounds.lean#L128-L140) · [statement](../frontier/RegionRounds.lean#L128-L136) · [proof](../frontier/RegionRounds.lean#L137-L140) | [regionrounds L13](regionrounds.tex#L13), [regionrounds L20](regionrounds.tex#L20) |
| [`Flat.RegionRounds.Reply.interpreted`](../frontier/RegionRounds.lean#L143-L146) · [statement](../frontier/RegionRounds.lean#L143-L145) · [proof](../frontier/RegionRounds.lean#L146) | [regionrounds L13](regionrounds.tex#L13), [regionrounds L20](regionrounds.tex#L20) |
| [`Flat.RegionRounds.Trace`](../frontier/RegionRounds.lean#L150-L186) | §23 |
| [`Flat.RegionRounds.Trace.casesOn`](../frontier/RegionRounds.lean#L150-L186) | §23 |
| [`Flat.RegionRounds.Trace.rec`](../frontier/RegionRounds.lean#L150-L186) | §23 |
| [`Flat.RegionRounds.Trace.recOn`](../frontier/RegionRounds.lean#L150-L186) | §23 |
| [`Flat.RegionRounds.Trace.exhausted`](../frontier/RegionRounds.lean#L152-L156) | §23 |
| [`Flat.RegionRounds.Trace.failure`](../frontier/RegionRounds.lean#L157-L163) | §23 |
| [`Flat.RegionRounds.Trace.selected`](../frontier/RegionRounds.lean#L164-L174) | §23 |
| [`Flat.RegionRounds.Trace.again`](../frontier/RegionRounds.lean#L175-L186) | §23 |
| [`Flat.RegionRounds.call_le`](../frontier/RegionRounds.lean#L188-L190) (private) · [statement](../frontier/RegionRounds.lean#L188-L189) · [proof](../frontier/RegionRounds.lean#L190) | §23 |
| [`Flat.RegionRounds.Trace.correct`](../frontier/RegionRounds.lean#L192-L211) · [statement](../frontier/RegionRounds.lean#L192-L193) · [proof](../frontier/RegionRounds.lean#L194-L211) | [regionrounds L37](regionrounds.tex#L37), [regionrounds L46](regionrounds.tex#L46) |
| [`Flat.RegionRounds.Trace.preserve`](../frontier/RegionRounds.lean#L213-L221) · [statement](../frontier/RegionRounds.lean#L213-L215) · [proof](../frontier/RegionRounds.lean#L216-L221) | [regionrounds L59](regionrounds.tex#L59) |
| [`Flat.RegionRounds.liftTrace`](../frontier/RegionRounds.lean#L227-L253) · [statement](../frontier/RegionRounds.lean#L227-L230) · [proof](../frontier/RegionRounds.lean#L231-L253) | [regionrounds L49](regionrounds.tex#L49) |
| [`Flat.RegionRounds.charge`](../frontier/RegionRounds.lean#L257-L259) | §23 |
| [`Flat.RegionRounds.charge_le`](../frontier/RegionRounds.lean#L261-L276) · [statement](../frontier/RegionRounds.lean#L261-L262) · [proof](../frontier/RegionRounds.lean#L263-L276) | [regionrounds L37](regionrounds.tex#L37), [regionrounds L46](regionrounds.tex#L46) |
| [`Flat.RegionRounds.Continuation`](../frontier/RegionRounds.lean#L279-L285) | §23 |
| [`Flat.RegionRounds.Started.mk`](../frontier/RegionRounds.lean#L287) | §23 |
| [`Flat.RegionRounds.Started`](../frontier/RegionRounds.lean#L287-L293) | §23 |
| [`Flat.RegionRounds.Started.casesOn`](../frontier/RegionRounds.lean#L287-L293) | §23 |
| [`Flat.RegionRounds.Started.rec`](../frontier/RegionRounds.lean#L287-L293) | §23 |
| [`Flat.RegionRounds.Started.recOn`](../frontier/RegionRounds.lean#L287-L293) | §23 |
| [`Flat.RegionRounds.Started.words`](../frontier/RegionRounds.lean#L288) | §23 |
| [`Flat.RegionRounds.Started.graph`](../frontier/RegionRounds.lean#L289) | §23 |
| [`Flat.RegionRounds.Started.keep`](../frontier/RegionRounds.lean#L290) | §23 |
| [`Flat.RegionRounds.Started.dag`](../frontier/RegionRounds.lean#L291) | §23 |
| [`Flat.RegionRounds.Started.trace`](../frontier/RegionRounds.lean#L293) | §23 |
| [`Flat.RegionRounds.Started.ready`](../frontier/RegionRounds.lean#L295-L306) · [statement](../frontier/RegionRounds.lean#L295-L297) · [proof](../frontier/RegionRounds.lean#L298-L306) | §23 |
| [`Flat.RegionRounds.lift`](../frontier/RegionRounds.lean#L308-L330) · [statement](../frontier/RegionRounds.lean#L308-L310) · [proof](../frontier/RegionRounds.lean#L311-L330) | §23 |
| [`Flat.RegionRounds.execute`](../frontier/RegionRounds.lean#L332-L336) · [statement](../frontier/RegionRounds.lean#L332-L334) · [proof](../frontier/RegionRounds.lean#L335-L336) | [regionrounds L37](regionrounds.tex#L37), [regionrounds L46](regionrounds.tex#L46) |

### [MedianClear](../frontier/MedianClear.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.MedianClear.program`](../frontier/MedianClear.lean#L9-L10) | §23 |
| [`Flat.MedianClear.fixed`](../frontier/MedianClear.lean#L12-L15) · [statement](../frontier/MedianClear.lean#L12) · [proof](../frontier/MedianClear.lean#L13-L15) | §23 |
| [`Flat.MedianClear.bank`](../frontier/MedianClear.lean#L17) | §23 |
| [`Flat.MedianClear.next`](../frontier/MedianClear.lean#L21-L37) (private) · [statement](../frontier/MedianClear.lean#L21-L22) · [proof](../frontier/MedianClear.lean#L23-L37) | §23 |
| [`Flat.MedianClear.loop`](../frontier/MedianClear.lean#L39-L59) (private) · [statement](../frontier/MedianClear.lean#L39-L41) · [proof](../frontier/MedianClear.lean#L42-L59) | [medianclear L10](medianclear.tex#L10) |
| [`Flat.MedianClear.cost`](../frontier/MedianClear.lean#L61) | §23 |
| [`Flat.MedianClear.Cleared.mk`](../frontier/MedianClear.lean#L63) | §23 |
| [`Flat.MedianClear.Cleared`](../frontier/MedianClear.lean#L63-L68) | §23 |
| [`Flat.MedianClear.Cleared.casesOn`](../frontier/MedianClear.lean#L63-L68) | §23 |
| [`Flat.MedianClear.Cleared.rec`](../frontier/MedianClear.lean#L63-L68) | §23 |
| [`Flat.MedianClear.Cleared.recOn`](../frontier/MedianClear.lean#L63-L68) | §23 |
| [`Flat.MedianClear.Cleared.words`](../frontier/MedianClear.lean#L64) | §23 |
| [`Flat.MedianClear.Cleared.frame`](../frontier/MedianClear.lean#L65) | §23 |
| [`Flat.MedianClear.Cleared.zero`](../frontier/MedianClear.lean#L66) | §23 |
| [`Flat.MedianClear.Cleared.trace`](../frontier/MedianClear.lean#L67) | §23 |
| [`Flat.MedianClear.Cleared.halt`](../frontier/MedianClear.lean#L68) | §23 |
| [`Flat.MedianClear.execute`](../frontier/MedianClear.lean#L70-L82) · [statement](../frontier/MedianClear.lean#L70-L71) · [proof](../frontier/MedianClear.lean#L72-L82) | [medianclear L4](medianclear.tex#L4), [medianclear L10](medianclear.tex#L10) |

### [NetMasks](../frontier/NetMasks.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.NetMasks.room`](../frontier/NetMasks.lean#L19-L27) · [statement](../frontier/NetMasks.lean#L19) · [proof](../frontier/NetMasks.lean#L20-L27) | [netbuild L51](netbuild.tex#L51), [netflow L48](netflow.tex#L48), [netmasks L34](netmasks.tex#L34), [netmasks L39](netmasks.tex#L39), [netmedian L31](netmedian.tex#L31) |
| [`Flat.NetMasks.cost`](../frontier/NetMasks.lean#L29) | [netmasks L3](netmasks.tex#L3) |
| [`Flat.NetMasks.cost_le`](../frontier/NetMasks.lean#L31-L33) · [statement](../frontier/NetMasks.lean#L31) · [proof](../frontier/NetMasks.lean#L32-L33) | [netmasks L12](netmasks.tex#L12), [netmasks L22](netmasks.tex#L22) |
| [`Flat.NetMasks.Built.mk`](../frontier/NetMasks.lean#L35) | §23 |
| [`Flat.NetMasks.Built`](../frontier/NetMasks.lean#L35-L49) | [netmasks L3](netmasks.tex#L3) |
| [`Flat.NetMasks.Built.casesOn`](../frontier/NetMasks.lean#L35-L49) | §23 |
| [`Flat.NetMasks.Built.rec`](../frontier/NetMasks.lean#L35-L49) | §23 |
| [`Flat.NetMasks.Built.recOn`](../frontier/NetMasks.lean#L35-L49) | §23 |
| [`Flat.NetMasks.Built.words`](../frontier/NetMasks.lean#L37) | §23 |
| [`Flat.NetMasks.Built.frame`](../frontier/NetMasks.lean#L38) | §23 |
| [`Flat.NetMasks.Built.graph`](../frontier/NetMasks.lean#L39) | §23 |
| [`Flat.NetMasks.Built.w`](../frontier/NetMasks.lean#L40) | §23 |
| [`Flat.NetMasks.Built.s`](../frontier/NetMasks.lean#L41) | §23 |
| [`Flat.NetMasks.Built.t`](../frontier/NetMasks.lean#L42) | §23 |
| [`Flat.NetMasks.Built.u`](../frontier/NetMasks.lean#L43) | §23 |
| [`Flat.NetMasks.Built.i`](../frontier/NetMasks.lean#L44) | §23 |
| [`Flat.NetMasks.Built.dropped`](../frontier/NetMasks.lean#L45) | §23 |
| [`Flat.NetMasks.Built.trace`](../frontier/NetMasks.lean#L46) | §23 |
| [`Flat.NetMasks.emit`](../frontier/NetMasks.lean#L51-L55) (private) · [statement](../frontier/NetMasks.lean#L51-L53) · [proof](../frontier/NetMasks.lean#L54-L55) | [netmasks L22](netmasks.tex#L22) |
| [`Flat.NetMasks.execute`](../frontier/NetMasks.lean#L57-L82) · [statement](../frontier/NetMasks.lean#L57-L59) · [proof](../frontier/NetMasks.lean#L60-L82) | [netmasks L12](netmasks.tex#L12), [netmasks L22](netmasks.tex#L22) |

### [NetNodes](../frontier/NetNodes.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.NetNodes.key`](../frontier/NetNodes.lean#L19-L23) | [netnodes L3](netnodes.tex#L3) |
| [`Flat.NetNodes.key_orig`](../frontier/NetNodes.lean#L25) · [statement](../frontier/NetNodes.lean#L25) · [proof](../frontier/NetNodes.lean#L25) | §23 |
| [`Flat.NetNodes.key_gate`](../frontier/NetNodes.lean#L26) · [statement](../frontier/NetNodes.lean#L26) · [proof](../frontier/NetNodes.lean#L26) | §23 |
| [`Flat.NetNodes.key_source`](../frontier/NetNodes.lean#L27) · [statement](../frontier/NetNodes.lean#L27) · [proof](../frontier/NetNodes.lean#L27) | §23 |
| [`Flat.NetNodes.key_sink`](../frontier/NetNodes.lean#L28) · [statement](../frontier/NetNodes.lean#L28) · [proof](../frontier/NetNodes.lean#L28) | §23 |
| [`Flat.NetNodes.names`](../frontier/NetNodes.lean#L30-L36) · [statement](../frontier/NetNodes.lean#L30) · [proof](../frontier/NetNodes.lean#L31-L36) | [netnodes L15](netnodes.tex#L15) |
| [`Flat.NetNodes.program`](../frontier/NetNodes.lean#L41-L52) | §23 |
| [`Flat.NetNodes.fixed`](../frontier/NetNodes.lean#L54-L57) · [statement](../frontier/NetNodes.lean#L54) · [proof](../frontier/NetNodes.lean#L55-L57) | [netnodes L33](netnodes.tex#L33) |
| [`Flat.NetNodes.regs`](../frontier/NetNodes.lean#L59) | §23 |
| [`Flat.NetNodes.pc`](../frontier/NetNodes.lean#L61-L62) | §23 |
| [`Flat.NetNodes.plus`](../frontier/NetNodes.lean#L66-L72) (private) · [statement](../frontier/NetNodes.lean#L66-L69) · [proof](../frontier/NetNodes.lean#L70-L72) | §23 |
| [`Flat.NetNodes.pair`](../frontier/NetNodes.lean#L74-L80) (private) · [statement](../frontier/NetNodes.lean#L74) · [proof](../frontier/NetNodes.lean#L75-L80) | §23 |
| [`Flat.NetNodes.emit`](../frontier/NetNodes.lean#L82-L103) (private) · [statement](../frontier/NetNodes.lean#L82-L88) · [proof](../frontier/NetNodes.lean#L89-L103) | [netnodes L38](netnodes.tex#L38) |
| [`Flat.NetNodes.four`](../frontier/NetNodes.lean#L105) (private) | §23 |
| [`Flat.NetNodes.written`](../frontier/NetNodes.lean#L107-L109) (private) · [statement](../frontier/NetNodes.lean#L107-L108) · [proof](../frontier/NetNodes.lean#L109) | §23 |
| [`Flat.NetNodes.vertex`](../frontier/NetNodes.lean#L111-L141) (private) · [statement](../frontier/NetNodes.lean#L111-L114) · [proof](../frontier/NetNodes.lean#L115-L141) | §23 |
| [`Flat.NetNodes.terminals`](../frontier/NetNodes.lean#L143-L162) (private) · [statement](../frontier/NetNodes.lean#L143-L145) · [proof](../frontier/NetNodes.lean#L146-L162) | §23 |
| [`Flat.NetNodes.records`](../frontier/NetNodes.lean#L164-L165) (private) | §23 |
| [`Flat.NetNodes.scan`](../frontier/NetNodes.lean#L167-L196) (private) · [statement](../frontier/NetNodes.lean#L167-L172) · [proof](../frontier/NetNodes.lean#L173-L196) | §23 |
| [`Flat.NetNodes.entry`](../frontier/NetNodes.lean#L198-L199) | [netnodes L3](netnodes.tex#L3) |
| [`Flat.NetNodes.finish`](../frontier/NetNodes.lean#L201-L203) | §23 |
| [`Flat.NetNodes.cost`](../frontier/NetNodes.lean#L205) | §23 |
| [`Flat.NetNodes.cost_le`](../frontier/NetNodes.lean#L207-L209) · [statement](../frontier/NetNodes.lean#L207) · [proof](../frontier/NetNodes.lean#L208-L209) | [netnodes L19](netnodes.tex#L19), [netnodes L31](netnodes.tex#L31) |
| [`Flat.NetNodes.length`](../frontier/NetNodes.lean#L211-L214) · [statement](../frontier/NetNodes.lean#L211-L212) · [proof](../frontier/NetNodes.lean#L213-L214) | [netnodes L53](netnodes.tex#L53) |
| [`Flat.NetNodes.Built.mk`](../frontier/NetNodes.lean#L216) | §23 |
| [`Flat.NetNodes.Built`](../frontier/NetNodes.lean#L216-L224) | §23 |
| [`Flat.NetNodes.Built.casesOn`](../frontier/NetNodes.lean#L216-L224) | §23 |
| [`Flat.NetNodes.Built.rec`](../frontier/NetNodes.lean#L216-L224) | §23 |
| [`Flat.NetNodes.Built.recOn`](../frontier/NetNodes.lean#L216-L224) | §23 |
| [`Flat.NetNodes.Built.valid`](../frontier/NetNodes.lean#L217) | §23 |
| [`Flat.NetNodes.Built.words`](../frontier/NetNodes.lean#L218) | §23 |
| [`Flat.NetNodes.Built.frame`](../frontier/NetNodes.lean#L219) | §23 |
| [`Flat.NetNodes.Built.graph`](../frontier/NetNodes.lean#L220) | §23 |
| [`Flat.NetNodes.Built.nodes`](../frontier/NetNodes.lean#L221) | §23 |
| [`Flat.NetNodes.Built.written`](../frontier/NetNodes.lean#L222) | §23 |
| [`Flat.NetNodes.Built.start`](../frontier/NetNodes.lean#L223) | §23 |
| [`Flat.NetNodes.Built.trace`](../frontier/NetNodes.lean#L224) | §23 |
| [`Flat.NetNodes.Built.halt`](../frontier/NetNodes.lean#L226-L230) · [statement](../frontier/NetNodes.lean#L226-L227) · [proof](../frontier/NetNodes.lean#L228-L230) | [netnodes L19](netnodes.tex#L19), [netnodes L31](netnodes.tex#L31) |
| [`Flat.NetNodes.Built.bounded`](../frontier/NetNodes.lean#L232-L234) · [statement](../frontier/NetNodes.lean#L232-L233) · [proof](../frontier/NetNodes.lean#L234) | [netnodes L56](netnodes.tex#L56) |
| [`Flat.NetNodes.execute`](../frontier/NetNodes.lean#L236-L259) · [statement](../frontier/NetNodes.lean#L236-L239) · [proof](../frontier/NetNodes.lean#L240-L259) | [netnodes L19](netnodes.tex#L19), [netnodes L31](netnodes.tex#L31) |

### [NetVertex](../frontier/NetVertex.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.NetVertex.records`](../frontier/NetVertex.lean#L20-L25) | [netvertex L3](netvertex.tex#L3) |
| [`Flat.NetVertex.length_records`](../frontier/NetVertex.lean#L27-L33) · [statement](../frontier/NetVertex.lean#L27-L28) · [proof](../frontier/NetVertex.lean#L29-L33) | [netvertex L65](netvertex.tex#L65) |
| [`Flat.NetVertex.program`](../frontier/NetVertex.lean#L38-L63) | §23 |
| [`Flat.NetVertex.fixed`](../frontier/NetVertex.lean#L65-L68) · [statement](../frontier/NetVertex.lean#L65) · [proof](../frontier/NetVertex.lean#L66-L68) | [netvertex L37](netvertex.tex#L37) |
| [`Flat.NetVertex.Bank.mk`](../frontier/NetVertex.lean#L70) | §23 |
| [`Flat.NetVertex.Bank.mk.noConfusion`](../frontier/NetVertex.lean#L70) | §23 |
| [`Flat.NetVertex.Bank`](../frontier/NetVertex.lean#L70-L80) | §23 |
| [`Flat.NetVertex.Bank.casesOn`](../frontier/NetVertex.lean#L70-L80) | §23 |
| [`Flat.NetVertex.Bank.noConfusion`](../frontier/NetVertex.lean#L70-L80) | §23 |
| [`Flat.NetVertex.Bank.rec`](../frontier/NetVertex.lean#L70-L80) | §23 |
| [`Flat.NetVertex.Bank.recOn`](../frontier/NetVertex.lean#L70-L80) | §23 |
| [`Flat.NetVertex.Bank.mem`](../frontier/NetVertex.lean#L71) | §23 |
| [`Flat.NetVertex.Bank.q`](../frontier/NetVertex.lean#L72) | §23 |
| [`Flat.NetVertex.Bank.p`](../frontier/NetVertex.lean#L73) | §23 |
| [`Flat.NetVertex.Bank.i`](../frontier/NetVertex.lean#L74) | §23 |
| [`Flat.NetVertex.Bank.e`](../frontier/NetVertex.lean#L75) | §23 |
| [`Flat.NetVertex.Bank.j`](../frontier/NetVertex.lean#L76) | §23 |
| [`Flat.NetVertex.Bank.u`](../frontier/NetVertex.lean#L77) | §23 |
| [`Flat.NetVertex.Bank.x`](../frontier/NetVertex.lean#L78) | §23 |
| [`Flat.NetVertex.Bank.y`](../frontier/NetVertex.lean#L79) | §23 |
| [`Flat.NetVertex.Bank.z`](../frontier/NetVertex.lean#L80) | §23 |
| [`Flat.NetVertex.Bank.data`](../frontier/NetVertex.lean#L82-L83) | §23 |
| [`Flat.NetVertex.entry`](../frontier/NetVertex.lean#L85-L86) | [netvertex L3](netvertex.tex#L3) |
| [`Flat.NetVertex.cost`](../frontier/NetVertex.lean#L88) | §23 |
| [`Flat.NetVertex.cost_le`](../frontier/NetVertex.lean#L90-L92) · [statement](../frontier/NetVertex.lean#L90) · [proof](../frontier/NetVertex.lean#L91-L92) | [netvertex L23](netvertex.tex#L23), [netvertex L35](netvertex.tex#L35) |
| [`Flat.NetVertex.Bank.put`](../frontier/NetVertex.lean#L94-L102) (private) | §23 |
| [`Flat.NetVertex.Bank.set`](../frontier/NetVertex.lean#L104-L109) (private) · [statement](../frontier/NetVertex.lean#L104-L105) · [proof](../frontier/NetVertex.lean#L106-L109) | §23 |
| [`Flat.NetVertex.Run`](../frontier/NetVertex.lean#L111-L112) | §23 |
| [`Flat.NetVertex.load`](../frontier/NetVertex.lean#L116-L120) (private) · [statement](../frontier/NetVertex.lean#L116-L118) · [proof](../frontier/NetVertex.lean#L119-L120) | §23 |
| [`Flat.NetVertex.alu`](../frontier/NetVertex.lean#L122-L127) (private) · [statement](../frontier/NetVertex.lean#L122-L125) · [proof](../frontier/NetVertex.lean#L126-L127) | §23 |
| [`Flat.NetVertex.Bank.store`](../frontier/NetVertex.lean#L129) (private) | §23 |
| [`Flat.NetVertex.Bank.emit`](../frontier/NetVertex.lean#L131) (private) | §23 |
| [`Flat.NetVertex.save`](../frontier/NetVertex.lean#L133-L136) (private) · [statement](../frontier/NetVertex.lean#L133-L134) · [proof](../frontier/NetVertex.lean#L135-L136) | §23 |
| [`Flat.NetVertex.inc`](../frontier/NetVertex.lean#L138-L141) (private) · [statement](../frontier/NetVertex.lean#L138-L140) · [proof](../frontier/NetVertex.lean#L141) | §23 |
| [`Flat.NetVertex.emit`](../frontier/NetVertex.lean#L143-L146) (private) · [statement](../frontier/NetVertex.lean#L143-L145) · [proof](../frontier/NetVertex.lean#L146) | §23 |
| [`Flat.NetVertex.choose`](../frontier/NetVertex.lean#L148-L175) (private) · [statement](../frontier/NetVertex.lean#L148-L157) · [proof](../frontier/NetVertex.lean#L158-L175) | [netvertex L45](netvertex.tex#L45) |
| [`Flat.NetVertex.triple`](../frontier/NetVertex.lean#L177-L178) (private) | §23 |
| [`Flat.NetVertex.written`](../frontier/NetVertex.lean#L180-L188) (private) · [statement](../frontier/NetVertex.lean#L180-L181) · [proof](../frontier/NetVertex.lean#L182-L188) | §23 |
| [`Flat.NetVertex.union`](../frontier/NetVertex.lean#L190-L191) (private) · [statement](../frontier/NetVertex.lean#L190-L191) · [proof](../frontier/NetVertex.lean#L191) | §23 |
| [`Flat.NetVertex.bit_le`](../frontier/NetVertex.lean#L193) (private) · [statement](../frontier/NetVertex.lean#L193) · [proof](../frontier/NetVertex.lean#L193) | §23 |
| [`Flat.NetVertex.first`](../frontier/NetVertex.lean#L195-L216) (private) · [statement](../frontier/NetVertex.lean#L195-L200) · [proof](../frontier/NetVertex.lean#L201-L216) | §23 |
| [`Flat.NetVertex.second`](../frontier/NetVertex.lean#L218-L228) (private) · [statement](../frontier/NetVertex.lean#L218-L222) · [proof](../frontier/NetVertex.lean#L223-L228) | §23 |
| [`Flat.NetVertex.third`](../frontier/NetVertex.lean#L230-L239) (private) · [statement](../frontier/NetVertex.lean#L230-L233) · [proof](../frontier/NetVertex.lean#L234-L239) | §23 |
| [`Flat.NetVertex.fourth`](../frontier/NetVertex.lean#L241-L256) (private) · [statement](../frontier/NetVertex.lean#L241-L245) · [proof](../frontier/NetVertex.lean#L246-L256) | §23 |
| [`Flat.NetVertex.Inputs.mk`](../frontier/NetVertex.lean#L260) (private) | §23 |
| [`Flat.NetVertex.Inputs`](../frontier/NetVertex.lean#L260-L266) (private) | §23 |
| [`Flat.NetVertex.Inputs.casesOn`](../frontier/NetVertex.lean#L260-L266) (private) | §23 |
| [`Flat.NetVertex.Inputs.rec`](../frontier/NetVertex.lean#L260-L266) (private) | §23 |
| [`Flat.NetVertex.Inputs.recOn`](../frontier/NetVertex.lean#L260-L266) (private) | §23 |
| [`Flat.NetVertex.Inputs.w`](../frontier/NetVertex.lean#L261) (private) | §23 |
| [`Flat.NetVertex.Inputs.s`](../frontier/NetVertex.lean#L262) (private) | §23 |
| [`Flat.NetVertex.Inputs.t`](../frontier/NetVertex.lean#L263) (private) | §23 |
| [`Flat.NetVertex.Inputs.u`](../frontier/NetVertex.lean#L264) (private) | §23 |
| [`Flat.NetVertex.Inputs.i`](../frontier/NetVertex.lean#L265) (private) | §23 |
| [`Flat.NetVertex.Inputs.d`](../frontier/NetVertex.lean#L266) (private) | §23 |
| [`Flat.NetVertex.Inputs.carry`](../frontier/NetVertex.lean#L268-L274) (private) · [statement](../frontier/NetVertex.lean#L268-L269) · [proof](../frontier/NetVertex.lean#L270-L274) | §23 |
| [`Flat.NetVertex.iteration`](../frontier/NetVertex.lean#L276-L302) (private) · [statement](../frontier/NetVertex.lean#L276-L281) · [proof](../frontier/NetVertex.lean#L282-L302) | [netvertex L58](netvertex.tex#L58) |
| [`Flat.NetVertex.scan`](../frontier/NetVertex.lean#L304-L335) (private) · [statement](../frontier/NetVertex.lean#L304-L310) · [proof](../frontier/NetVertex.lean#L311-L335) | [netvertex L60](netvertex.tex#L60) |
| [`Flat.NetVertex.Written.mk`](../frontier/NetVertex.lean#L337) | §23 |
| [`Flat.NetVertex.Written`](../frontier/NetVertex.lean#L337-L351) | §23 |
| [`Flat.NetVertex.Written.casesOn`](../frontier/NetVertex.lean#L337-L351) | §23 |
| [`Flat.NetVertex.Written.rec`](../frontier/NetVertex.lean#L337-L351) | §23 |
| [`Flat.NetVertex.Written.recOn`](../frontier/NetVertex.lean#L337-L351) | §23 |
| [`Flat.NetVertex.Written.valid`](../frontier/NetVertex.lean#L339) | §23 |
| [`Flat.NetVertex.Written.words`](../frontier/NetVertex.lean#L340) | §23 |
| [`Flat.NetVertex.Written.frame`](../frontier/NetVertex.lean#L341) | §23 |
| [`Flat.NetVertex.Written.graph`](../frontier/NetVertex.lean#L342) | §23 |
| [`Flat.NetVertex.Written.output`](../frontier/NetVertex.lean#L343) | §23 |
| [`Flat.NetVertex.Written.written`](../frontier/NetVertex.lean#L344) | §23 |
| [`Flat.NetVertex.Written.initial`](../frontier/NetVertex.lean#L345) | §23 |
| [`Flat.NetVertex.Written.trace`](../frontier/NetVertex.lean#L346) | §23 |
| [`Flat.NetVertex.Written.halt`](../frontier/NetVertex.lean#L350) | §23 |
| [`Flat.NetVertex.Written.le`](../frontier/NetVertex.lean#L351) | §23 |
| [`Flat.NetVertex.Written.bounded`](../frontier/NetVertex.lean#L353-L355) · [statement](../frontier/NetVertex.lean#L353-L354) · [proof](../frontier/NetVertex.lean#L355) | [netvertex L23](netvertex.tex#L23), [netvertex L35](netvertex.tex#L35) |
| [`Flat.NetVertex.execute`](../frontier/NetVertex.lean#L357-L383) · [statement](../frontier/NetVertex.lean#L357-L362) · [proof](../frontier/NetVertex.lean#L363-L383) | [netvertex L23](netvertex.tex#L23), [netvertex L35](netvertex.tex#L35) |

### [NetArc](../frontier/NetArc.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.NetArc.records`](../frontier/NetArc.lean#L17-L18) | [netarc L3](netarc.tex#L3) |
| [`Flat.NetArc.length_records`](../frontier/NetArc.lean#L20-L27) · [statement](../frontier/NetArc.lean#L20-L21) · [proof](../frontier/NetArc.lean#L22-L27) | [netarc L49](netarc.tex#L49) |
| [`Flat.NetArc.program`](../frontier/NetArc.lean#L32-L41) | §23 |
| [`Flat.NetArc.fixed`](../frontier/NetArc.lean#L43-L46) · [statement](../frontier/NetArc.lean#L43) · [proof](../frontier/NetArc.lean#L44-L46) | [netarc L29](netarc.tex#L29) |
| [`Flat.NetArc.Bank.mk`](../frontier/NetArc.lean#L48) | §23 |
| [`Flat.NetArc.Bank.mk.noConfusion`](../frontier/NetArc.lean#L48) | §23 |
| [`Flat.NetArc.Bank`](../frontier/NetArc.lean#L48-L56) | §23 |
| [`Flat.NetArc.Bank.casesOn`](../frontier/NetArc.lean#L48-L56) | §23 |
| [`Flat.NetArc.Bank.noConfusion`](../frontier/NetArc.lean#L48-L56) | §23 |
| [`Flat.NetArc.Bank.rec`](../frontier/NetArc.lean#L48-L56) | §23 |
| [`Flat.NetArc.Bank.recOn`](../frontier/NetArc.lean#L48-L56) | §23 |
| [`Flat.NetArc.Bank.mem`](../frontier/NetArc.lean#L49) | §23 |
| [`Flat.NetArc.Bank.i`](../frontier/NetArc.lean#L50) | §23 |
| [`Flat.NetArc.Bank.e`](../frontier/NetArc.lean#L51) | §23 |
| [`Flat.NetArc.Bank.j`](../frontier/NetArc.lean#L52) | §23 |
| [`Flat.NetArc.Bank.q`](../frontier/NetArc.lean#L53) | §23 |
| [`Flat.NetArc.Bank.cap`](../frontier/NetArc.lean#L54) | §23 |
| [`Flat.NetArc.Bank.x`](../frontier/NetArc.lean#L55) | §23 |
| [`Flat.NetArc.Bank.y`](../frontier/NetArc.lean#L56) | §23 |
| [`Flat.NetArc.Bank.data`](../frontier/NetArc.lean#L58-L59) | §23 |
| [`Flat.NetArc.first`](../frontier/NetArc.lean#L61) | §23 |
| [`Flat.NetArc.limit`](../frontier/NetArc.lean#L62) | §23 |
| [`Flat.NetArc.entry`](../frontier/NetArc.lean#L64-L65) | [netarc L3](netarc.tex#L3) |
| [`Flat.NetArc.finish`](../frontier/NetArc.lean#L67-L68) | §23 |
| [`Flat.NetArc.Run`](../frontier/NetArc.lean#L70-L71) | §23 |
| [`Flat.NetArc.Bank.put`](../frontier/NetArc.lean#L73-L80) (private) | §23 |
| [`Flat.NetArc.Bank.set`](../frontier/NetArc.lean#L82-L88) (private) · [statement](../frontier/NetArc.lean#L82-L84) · [proof](../frontier/NetArc.lean#L85-L88) | §23 |
| [`Flat.NetArc.add`](../frontier/NetArc.lean#L92-L99) (private) · [statement](../frontier/NetArc.lean#L92-L96) · [proof](../frontier/NetArc.lean#L97-L99) | §23 |
| [`Flat.NetArc.load`](../frontier/NetArc.lean#L101-L107) (private) · [statement](../frontier/NetArc.lean#L101-L104) · [proof](../frontier/NetArc.lean#L105-L107) | §23 |
| [`Flat.NetArc.save`](../frontier/NetArc.lean#L109-L114) (private) · [statement](../frontier/NetArc.lean#L109-L112) · [proof](../frontier/NetArc.lean#L113-L114) | §23 |
| [`Flat.NetArc.store`](../frontier/NetArc.lean#L116-L117) (private) | §23 |
| [`Flat.NetArc.emit`](../frontier/NetArc.lean#L119-L139) (private) · [statement](../frontier/NetArc.lean#L119-L122) · [proof](../frontier/NetArc.lean#L123-L139) | [netarc L40](netarc.tex#L40) |
| [`Flat.NetArc.writes`](../frontier/NetArc.lean#L141-L149) (private) · [statement](../frontier/NetArc.lean#L141-L142) · [proof](../frontier/NetArc.lean#L143-L149) | §23 |
| [`Flat.NetArc.loop`](../frontier/NetArc.lean#L155-L188) (private) · [statement](../frontier/NetArc.lean#L155-L160) · [proof](../frontier/NetArc.lean#L161-L188) | [netarc L42](netarc.tex#L42) |
| [`Flat.NetArc.cost`](../frontier/NetArc.lean#L190) | §23 |
| [`Flat.NetArc.cost_le`](../frontier/NetArc.lean#L192-L194) · [statement](../frontier/NetArc.lean#L192) · [proof](../frontier/NetArc.lean#L193-L194) | [netarc L16](netarc.tex#L16), [netarc L27](netarc.tex#L27) |
| [`Flat.NetArc.Written.mk`](../frontier/NetArc.lean#L196) | §23 |
| [`Flat.NetArc.Written`](../frontier/NetArc.lean#L196-L203) | §23 |
| [`Flat.NetArc.Written.casesOn`](../frontier/NetArc.lean#L196-L203) | §23 |
| [`Flat.NetArc.Written.rec`](../frontier/NetArc.lean#L196-L203) | §23 |
| [`Flat.NetArc.Written.recOn`](../frontier/NetArc.lean#L196-L203) | §23 |
| [`Flat.NetArc.Written.words`](../frontier/NetArc.lean#L197) | §23 |
| [`Flat.NetArc.Written.frame`](../frontier/NetArc.lean#L198) | §23 |
| [`Flat.NetArc.Written.records`](../frontier/NetArc.lean#L199) | §23 |
| [`Flat.NetArc.Written.graph`](../frontier/NetArc.lean#L200) | §23 |
| [`Flat.NetArc.Written.start`](../frontier/NetArc.lean#L201) | §23 |
| [`Flat.NetArc.Written.trace`](../frontier/NetArc.lean#L202) | §23 |
| [`Flat.NetArc.Written.halt`](../frontier/NetArc.lean#L203) | §23 |
| [`Flat.NetArc.Written.bounded`](../frontier/NetArc.lean#L205-L207) · [statement](../frontier/NetArc.lean#L205-L207) · [proof](../frontier/NetArc.lean#L207) | [netarc L16](netarc.tex#L16), [netarc L27](netarc.tex#L27) |
| [`Flat.NetArc.Written.written`](../frontier/NetArc.lean#L209-L213) · [statement](../frontier/NetArc.lean#L209-L210) · [proof](../frontier/NetArc.lean#L211-L213) | §23 |
| [`Flat.NetArc.execute`](../frontier/NetArc.lean#L215-L247) · [statement](../frontier/NetArc.lean#L215-L217) · [proof](../frontier/NetArc.lean#L218-L247) | [netarc L16](netarc.tex#L16), [netarc L27](netarc.tex#L27) |

### [NetLayout](../frontier/NetLayout.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.NetLayout.record`](../frontier/NetLayout.lean#L18-L19) | [netbuild L3](netbuild.tex#L3) |
| [`Flat.NetLayout.stream`](../frontier/NetLayout.lean#L21-L22) | [netbuild L3](netbuild.tex#L3) |
| [`Flat.NetLayout.length`](../frontier/NetLayout.lean#L24-L31) · [statement](../frontier/NetLayout.lean#L24-L25) · [proof](../frontier/NetLayout.lean#L26-L31) | [netbuild L9](netbuild.tex#L9) |
| [`Flat.NetLayout.ordered`](../frontier/NetLayout.lean#L33-L49) · [statement](../frontier/NetLayout.lean#L33-L36) · [proof](../frontier/NetLayout.lean#L37-L49) | [netbuild L12](netbuild.tex#L12), [netbuild L18](netbuild.tex#L18) |
| [`Flat.NetLayout.value`](../frontier/NetLayout.lean#L53-L58) · [statement](../frontier/NetLayout.lean#L53-L57) · [proof](../frontier/NetLayout.lean#L58) | [netflow L24](netflow.tex#L24), [netflow L37](netflow.tex#L37), [netflow L57](netflow.tex#L57), [netflow L76](netflow.tex#L76) |
| [`Flat.NetLayout.clock`](../frontier/NetLayout.lean#L60-L61) | §23 |
| [`Flat.NetLayout.lower`](../frontier/NetLayout.lean#L63-L71) · [statement](../frontier/NetLayout.lean#L63-L65) · [proof](../frontier/NetLayout.lean#L66-L71) | [netbuild L78](netbuild.tex#L78) |
| [`Flat.NetLayout.budget`](../frontier/NetLayout.lean#L73-L78) · [statement](../frontier/NetLayout.lean#L73) · [proof](../frontier/NetLayout.lean#L74-L78) | [netbuild L59](netbuild.tex#L59), [netbuild L65](netbuild.tex#L65) |

### [NetBuild](../frontier/NetBuild.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.NetBuild.wireBase`](../frontier/NetBuild.lean#L17) | [netbuild L3](netbuild.tex#L3) |
| [`Flat.NetBuild.cost`](../frontier/NetBuild.lean#L19-L20) | §23 |
| [`Flat.NetBuild.cost_le`](../frontier/NetBuild.lean#L22-L28) · [statement](../frontier/NetBuild.lean#L22) · [proof](../frontier/NetBuild.lean#L23-L28) | [netbuild L59](netbuild.tex#L59), [netbuild L65](netbuild.tex#L65) |
| [`Flat.NetBuild.order`](../frontier/NetBuild.lean#L32-L44) · [statement](../frontier/NetBuild.lean#L32-L35) · [proof](../frontier/NetBuild.lean#L36-L44) | [netbuild L12](netbuild.tex#L12), [netbuild L18](netbuild.tex#L18), [netbuild L43](netbuild.tex#L43) |
| [`Flat.NetBuild.Built.mk`](../frontier/NetBuild.lean#L46) | §23 |
| [`Flat.NetBuild.Built`](../frontier/NetBuild.lean#L46-L57) | §23 |
| [`Flat.NetBuild.Built.casesOn`](../frontier/NetBuild.lean#L46-L57) | §23 |
| [`Flat.NetBuild.Built.rec`](../frontier/NetBuild.lean#L46-L57) | §23 |
| [`Flat.NetBuild.Built.recOn`](../frontier/NetBuild.lean#L46-L57) | §23 |
| [`Flat.NetBuild.Built.words`](../frontier/NetBuild.lean#L48) | §23 |
| [`Flat.NetBuild.Built.graph`](../frontier/NetBuild.lean#L49) | §23 |
| [`Flat.NetBuild.Built.keep`](../frontier/NetBuild.lean#L50) | §23 |
| [`Flat.NetBuild.Built.nodes`](../frontier/NetBuild.lean#L51) | §23 |
| [`Flat.NetBuild.Built.wires`](../frontier/NetBuild.lean#L53) | §23 |
| [`Flat.NetBuild.Built.trace`](../frontier/NetBuild.lean#L54) | §23 |
| [`Flat.NetBuild.execute`](../frontier/NetBuild.lean#L59-L102) · [statement](../frontier/NetBuild.lean#L59-L61) · [proof](../frontier/NetBuild.lean#L62-L102) | [netbuild L33](netbuild.tex#L33), [netbuild L43](netbuild.tex#L43) |
| [`Flat.NetBuild.paid`](../frontier/NetBuild.lean#L106-L110) · [statement](../frontier/NetBuild.lean#L106-L107) · [proof](../frontier/NetBuild.lean#L108-L110) | [netbuild L59](netbuild.tex#L59), [netbuild L65](netbuild.tex#L65) |

### [FlowData](../frontier/FlowData.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowData.Cell`](../frontier/FlowData.lean#L11-L14) | [flowrows L3](flowrows.tex#L3) |
| [`Flat.FlowData.Row`](../frontier/FlowData.lean#L16-L19) | [flowrows L3](flowrows.tex#L3) |
| [`Flat.FlowData.wire`](../frontier/FlowData.lean#L21) | [flowsetup L3](flowsetup.tex#L3) |
| [`Flat.FlowData.rows`](../frontier/FlowData.lean#L23-L24) | [flowrows L47](flowrows.tex#L47), [flowrun L45](flowrun.tex#L45), [flowsetup L3](flowsetup.tex#L3) |

### [FlowSetup](../frontier/FlowSetup.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowSetup.wire_injective`](../frontier/FlowSetup.lean#L17-L19) · [statement](../frontier/FlowSetup.lean#L17) · [proof](../frontier/FlowSetup.lean#L18-L19) | [flowsetup L22](flowsetup.tex#L22) |
| [`Flat.FlowSetup.wire_range`](../frontier/FlowSetup.lean#L21-L23) · [statement](../frontier/FlowSetup.lean#L21-L22) · [proof](../frontier/FlowSetup.lean#L23) | [flowsetup L22](flowsetup.tex#L22) |
| [`Flat.FlowSetup.wire_at`](../frontier/FlowSetup.lean#L25-L27) · [statement](../frontier/FlowSetup.lean#L25-L26) · [proof](../frontier/FlowSetup.lean#L27) | [flowsetup L25](flowsetup.tex#L25) |
| [`Flat.FlowSetup.holds_iff`](../frontier/FlowSetup.lean#L29-L43) · [statement](../frontier/FlowSetup.lean#L29-L30) · [proof](../frontier/FlowSetup.lean#L31-L43) | [flowcall L41](flowcall.tex#L41), [flowcall L49](flowcall.tex#L49), [flowsetup L12](flowsetup.tex#L12), [flowsetup L18](flowsetup.tex#L18) |
| [`Flat.FlowSetup.write_word`](../frontier/FlowSetup.lean#L47-L55) · [statement](../frontier/FlowSetup.lean#L47-L50) · [proof](../frontier/FlowSetup.lean#L51-L55) | [flowsetup L12](flowsetup.tex#L12), [flowsetup L18](flowsetup.tex#L18) |
| [`Flat.FlowSetup.ready`](../frontier/FlowSetup.lean#L59-L60) | [flowsetup L31](flowsetup.tex#L31) |
| [`Flat.FlowSetup.ticks`](../frontier/FlowSetup.lean#L62-L63) | [flowsetup L31](flowsetup.tex#L31) |
| [`Flat.FlowSetup.wipe`](../frontier/FlowSetup.lean#L65-L75) (private) · [statement](../frontier/FlowSetup.lean#L65-L66) · [proof](../frontier/FlowSetup.lean#L67-L75) | [flowsetup L51](flowsetup.tex#L51) |
| [`Flat.FlowSetup.load`](../frontier/FlowSetup.lean#L77-L92) (private) · [statement](../frontier/FlowSetup.lean#L77-L81) · [proof](../frontier/FlowSetup.lean#L82-L92) | [flowsetup L58](flowsetup.tex#L58) |
| [`Flat.FlowSetup.setup`](../frontier/FlowSetup.lean#L94-L103) · [statement](../frontier/FlowSetup.lean#L94-L96) · [proof](../frontier/FlowSetup.lean#L97-L103) | [flowsetup L38](flowsetup.tex#L38), [flowsetup L48](flowsetup.tex#L48) |
| [`Flat.FlowSetup.run_eq`](../frontier/FlowSetup.lean#L105-L109) · [statement](../frontier/FlowSetup.lean#L105-L107) · [proof](../frontier/FlowSetup.lean#L108-L109) | [flowsetup L38](flowsetup.tex#L38), [flowsetup L48](flowsetup.tex#L48) |
| [`Flat.FlowSetup.safe`](../frontier/FlowSetup.lean#L113-L117) · [statement](../frontier/FlowSetup.lean#L113-L115) · [proof](../frontier/FlowSetup.lean#L116-L117) | [flowsetup L38](flowsetup.tex#L38), [flowsetup L48](flowsetup.tex#L48) |

### [FlowLink](../frontier/FlowLink.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowLink.program`](../frontier/FlowLink.lean#L18-L39) | §23 |
| [`Flat.FlowLink.fixed`](../frontier/FlowLink.lean#L41-L44) · [statement](../frontier/FlowLink.lean#L41) · [proof](../frontier/FlowLink.lean#L42-L44) | [flowrows L59](flowrows.tex#L59) |
| [`Flat.FlowLink.Bank.mk`](../frontier/FlowLink.lean#L46) | §23 |
| [`Flat.FlowLink.Bank.mk.noConfusion`](../frontier/FlowLink.lean#L46) | §23 |
| [`Flat.FlowLink.Bank`](../frontier/FlowLink.lean#L46-L57) | §23 |
| [`Flat.FlowLink.Bank.casesOn`](../frontier/FlowLink.lean#L46-L57) | §23 |
| [`Flat.FlowLink.Bank.noConfusion`](../frontier/FlowLink.lean#L46-L57) | §23 |
| [`Flat.FlowLink.Bank.rec`](../frontier/FlowLink.lean#L46-L57) | §23 |
| [`Flat.FlowLink.Bank.recOn`](../frontier/FlowLink.lean#L46-L57) | §23 |
| [`Flat.FlowLink.Bank.mem`](../frontier/FlowLink.lean#L47) | §23 |
| [`Flat.FlowLink.Bank.i`](../frontier/FlowLink.lean#L48) | §23 |
| [`Flat.FlowLink.Bank.e`](../frontier/FlowLink.lean#L49) | §23 |
| [`Flat.FlowLink.Bank.b`](../frontier/FlowLink.lean#L50) | §23 |
| [`Flat.FlowLink.Bank.p`](../frontier/FlowLink.lean#L51) | §23 |
| [`Flat.FlowLink.Bank.f`](../frontier/FlowLink.lean#L52) | §23 |
| [`Flat.FlowLink.Bank.u`](../frontier/FlowLink.lean#L53) | §23 |
| [`Flat.FlowLink.Bank.v`](../frontier/FlowLink.lean#L54) | §23 |
| [`Flat.FlowLink.Bank.k`](../frontier/FlowLink.lean#L55) | §23 |
| [`Flat.FlowLink.Bank.h`](../frontier/FlowLink.lean#L56) | §23 |
| [`Flat.FlowLink.Bank.x`](../frontier/FlowLink.lean#L57) | §23 |
| [`Flat.FlowLink.Bank.data`](../frontier/FlowLink.lean#L59-L60) | §23 |
| [`Flat.FlowLink.Bank.put`](../frontier/FlowLink.lean#L62-L72) (private) | §23 |
| [`Flat.FlowLink.Bank.set`](../frontier/FlowLink.lean#L74-L79) (private) · [statement](../frontier/FlowLink.lean#L74-L75) · [proof](../frontier/FlowLink.lean#L76-L79) | §23 |
| [`Flat.FlowLink.Run`](../frontier/FlowLink.lean#L81-L82) | §23 |
| [`Flat.FlowLink.load`](../frontier/FlowLink.lean#L86-L91) (private) · [statement](../frontier/FlowLink.lean#L86-L88) · [proof](../frontier/FlowLink.lean#L89-L91) | §23 |
| [`Flat.FlowLink.plus`](../frontier/FlowLink.lean#L93-L98) (private) · [statement](../frontier/FlowLink.lean#L93-L95) · [proof](../frontier/FlowLink.lean#L96-L98) | §23 |
| [`Flat.FlowLink.save`](../frontier/FlowLink.lean#L100-L104) (private) · [statement](../frontier/FlowLink.lean#L100-L102) · [proof](../frontier/FlowLink.lean#L103-L104) | §23 |
| [`Flat.FlowLink.push`](../frontier/FlowLink.lean#L108-L115) | §23 |
| [`Flat.FlowLink.fetch`](../frontier/FlowLink.lean#L117-L131) (private) · [statement](../frontier/FlowLink.lean#L117-L119) · [proof](../frontier/FlowLink.lean#L120-L131) | §23 |
| [`Flat.FlowLink.forward`](../frontier/FlowLink.lean#L133-L150) (private) · [statement](../frontier/FlowLink.lean#L133-L135) · [proof](../frontier/FlowLink.lean#L136-L150) | §23 |
| [`Flat.FlowLink.reverse`](../frontier/FlowLink.lean#L152-L169) (private) · [statement](../frontier/FlowLink.lean#L152-L154) · [proof](../frontier/FlowLink.lean#L155-L169) | §23 |
| [`Flat.FlowLink.insert`](../frontier/FlowLink.lean#L171-L172) | §23 |
| [`Flat.FlowLink.wire`](../frontier/FlowLink.lean#L174-L187) · [statement](../frontier/FlowLink.lean#L174-L179) · [proof](../frontier/FlowLink.lean#L180-L187) | §23 |
| [`Flat.FlowLink.away`](../frontier/FlowLink.lean#L189-L193) · [statement](../frontier/FlowLink.lean#L189-L190) · [proof](../frontier/FlowLink.lean#L191-L193) | §23 |
| [`Flat.FlowLink.frame`](../frontier/FlowLink.lean#L195-L196) · [statement](../frontier/FlowLink.lean#L195) · [proof](../frontier/FlowLink.lean#L196) | §23 |
| [`Flat.FlowLink.fields`](../frontier/FlowLink.lean#L198-L205) · [statement](../frontier/FlowLink.lean#L198-L201) · [proof](../frontier/FlowLink.lean#L202-L205) | §23 |

### [FlowRows](../frontier/FlowRows.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowData.Cell.move`](../frontier/FlowRows.lean#L23-L27) · [statement](../frontier/FlowRows.lean#L23-L24) · [proof](../frontier/FlowRows.lean#L25-L27) | [flowrows L35](flowrows.tex#L35) |
| [`Flat.FlowData.Row.move`](../frontier/FlowRows.lean#L29-L39) · [statement](../frontier/FlowRows.lean#L29-L30) · [proof](../frontier/FlowRows.lean#L31-L39) | §23 |
| [`Flat.FlowRows.extend`](../frontier/FlowRows.lean#L51-L78) (private) · [statement](../frontier/FlowRows.lean#L51-L57) · [proof](../frontier/FlowRows.lean#L58-L78) | [flowrows L22](flowrows.tex#L22), [flowrows L30](flowrows.tex#L30) |
| [`Flat.FlowRows.extendPair`](../frontier/FlowRows.lean#L80-L88) (private) · [statement](../frontier/FlowRows.lean#L80-L85) · [proof](../frontier/FlowRows.lean#L86-L88) | [flowrows L22](flowrows.tex#L22), [flowrows L30](flowrows.tex#L30) |
| [`Flat.FlowRows.buildRows`](../frontier/FlowRows.lean#L92-L144) (private) · [statement](../frontier/FlowRows.lean#L92-L102) · [proof](../frontier/FlowRows.lean#L103-L144) | §23 |
| [`Flat.FlowRows.clearEntry`](../frontier/FlowRows.lean#L146-L147) | §23 |
| [`Flat.FlowRows.entry`](../frontier/FlowRows.lean#L149-L150) | §23 |
| [`Flat.FlowRows.clearCost`](../frontier/FlowRows.lean#L152) | §23 |
| [`Flat.FlowRows.linkCost`](../frontier/FlowRows.lean#L153) | §23 |
| [`Flat.FlowRows.cost`](../frontier/FlowRows.lean#L154) | §23 |
| [`Flat.FlowRows.cost_le`](../frontier/FlowRows.lean#L157-L160) · [statement](../frontier/FlowRows.lean#L157-L158) · [proof](../frontier/FlowRows.lean#L159-L160) | [flowrows L42](flowrows.tex#L42), [flowrows L52](flowrows.tex#L52) |
| [`Flat.FlowRows.Built.mk`](../frontier/FlowRows.lean#L162) | §23 |
| [`Flat.FlowRows.Built`](../frontier/FlowRows.lean#L162-L175) | §23 |
| [`Flat.FlowRows.Built.casesOn`](../frontier/FlowRows.lean#L162-L175) | §23 |
| [`Flat.FlowRows.Built.rec`](../frontier/FlowRows.lean#L162-L175) | §23 |
| [`Flat.FlowRows.Built.recOn`](../frontier/FlowRows.lean#L162-L175) | §23 |
| [`Flat.FlowRows.Built.words`](../frontier/FlowRows.lean#L164) | §23 |
| [`Flat.FlowRows.Built.frame`](../frontier/FlowRows.lean#L165) | §23 |
| [`Flat.FlowRows.Built.rows`](../frontier/FlowRows.lean#L166) | §23 |
| [`Flat.FlowRows.Built.trace`](../frontier/FlowRows.lean#L168) | §23 |
| [`Flat.FlowRows.Built.halt`](../frontier/FlowRows.lean#L177-L189) · [statement](../frontier/FlowRows.lean#L177-L180) · [proof](../frontier/FlowRows.lean#L181-L189) | [flowrows L42](flowrows.tex#L42), [flowrows L52](flowrows.tex#L52) |
| [`Flat.FlowRows.execute`](../frontier/FlowRows.lean#L191-L220) · [statement](../frontier/FlowRows.lean#L191-L196) · [proof](../frontier/FlowRows.lean#L197-L220) | [flowrows L42](flowrows.tex#L42), [flowrows L52](flowrows.tex#L52) |

### [FlowStep](../frontier/FlowStep.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowStep.clearPC`](../frontier/FlowStep.lean#L16) | §23 |
| [`Flat.FlowStep.scanPC`](../frontier/FlowStep.lean#L17) | §23 |
| [`Flat.FlowStep.backPC`](../frontier/FlowStep.lean#L18) | §23 |
| [`Flat.FlowStep.sendPC`](../frontier/FlowStep.lean#L19) | §23 |
| [`Flat.FlowStep.haltPC`](../frontier/FlowStep.lean#L20) | §23 |
| [`Flat.FlowStep.program`](../frontier/FlowStep.lean#L24-L62) | [flowstep L3](flowstep.tex#L3) |
| [`Flat.FlowStep.fixed`](../frontier/FlowStep.lean#L64-L67) · [statement](../frontier/FlowStep.lean#L64) · [proof](../frontier/FlowStep.lean#L65-L67) | [flowstep L6](flowstep.tex#L6) |
| [`Flat.FlowStep.Bank.mk`](../frontier/FlowStep.lean#L69) | §23 |
| [`Flat.FlowStep.Bank.mk.noConfusion`](../frontier/FlowStep.lean#L69) | §23 |
| [`Flat.FlowStep.Bank`](../frontier/FlowStep.lean#L69-L81) | [flowstep L3](flowstep.tex#L3) |
| [`Flat.FlowStep.Bank.casesOn`](../frontier/FlowStep.lean#L69-L81) | §23 |
| [`Flat.FlowStep.Bank.noConfusion`](../frontier/FlowStep.lean#L69-L81) | §23 |
| [`Flat.FlowStep.Bank.rec`](../frontier/FlowStep.lean#L69-L81) | §23 |
| [`Flat.FlowStep.Bank.recOn`](../frontier/FlowStep.lean#L69-L81) | §23 |
| [`Flat.FlowStep.Bank.mem`](../frontier/FlowStep.lean#L70) | §23 |
| [`Flat.FlowStep.Bank.src`](../frontier/FlowStep.lean#L71) | §23 |
| [`Flat.FlowStep.Bank.dst`](../frontier/FlowStep.lean#L72) | §23 |
| [`Flat.FlowStep.Bank.head`](../frontier/FlowStep.lean#L73) | §23 |
| [`Flat.FlowStep.Bank.parent`](../frontier/FlowStep.lean#L74) | §23 |
| [`Flat.FlowStep.Bank.stack`](../frontier/FlowStep.lean#L75) | §23 |
| [`Flat.FlowStep.Bank.base`](../frontier/FlowStep.lean#L76) | §23 |
| [`Flat.FlowStep.Bank.e`](../frontier/FlowStep.lean#L77) | §23 |
| [`Flat.FlowStep.Bank.i`](../frontier/FlowStep.lean#L78) | §23 |
| [`Flat.FlowStep.Bank.sp`](../frontier/FlowStep.lean#L79) | §23 |
| [`Flat.FlowStep.Bank.budget`](../frontier/FlowStep.lean#L80) | §23 |
| [`Flat.FlowStep.Bank.v`](../frontier/FlowStep.lean#L81) | §23 |
| [`Flat.FlowStep.Bank.data`](../frontier/FlowStep.lean#L83-L84) | §23 |
| [`Flat.FlowStep.atPC`](../frontier/FlowStep.lean#L86) | §23 |
| [`Flat.FlowStep.Tick`](../frontier/FlowStep.lean#L88-L90) | [flowstep L3](flowstep.tex#L3) |
| [`Flat.FlowStep.Bank.clear`](../frontier/FlowStep.lean#L92-L93) | §23 |
| [`Flat.FlowStep.Bank.push`](../frontier/FlowStep.lean#L95-L96) | §23 |
| [`Flat.FlowStep.Bank.pop`](../frontier/FlowStep.lean#L98) | §23 |
| [`Flat.FlowStep.Bank.next`](../frontier/FlowStep.lean#L100-L101) | §23 |
| [`Flat.FlowStep.Bank.Usable`](../frontier/FlowStep.lean#L103-L105) | [flowstep L70](flowstep.tex#L70) |
| [`Flat.FlowStep.Bank.beginBack`](../frontier/FlowStep.lean#L107) | §23 |
| [`Flat.FlowStep.Bank.back`](../frontier/FlowStep.lean#L109-L110) | §23 |
| [`Flat.FlowStep.Bank.beginSend`](../frontier/FlowStep.lean#L112) | §23 |
| [`Flat.FlowStep.Bank.value`](../frontier/FlowStep.lean#L114-L116) | §23 |
| [`Flat.FlowStep.Bank.send`](../frontier/FlowStep.lean#L118-L119) | §23 |
| [`Flat.FlowStep.Bank.restart`](../frontier/FlowStep.lean#L121) | §23 |
| [`Flat.FlowStep.halt`](../frontier/FlowStep.lean#L125-L129) · [statement](../frontier/FlowStep.lean#L125-L126) · [proof](../frontier/FlowStep.lean#L127-L129) | [flowstep L92](flowstep.tex#L92) |
| [`Flat.FlowStep.idle`](../frontier/FlowStep.lean#L131-L133) · [statement](../frontier/FlowStep.lean#L131-L132) · [proof](../frontier/FlowStep.lean#L133) | [flowstep L97](flowstep.tex#L97) |
| [`Flat.FlowStep.Bank.bounded`](../frontier/FlowStep.lean#L135-L143) · [statement](../frontier/FlowStep.lean#L135-L140) · [proof](../frontier/FlowStep.lean#L141-L143) | [flowstep L23](flowstep.tex#L23) |
| [`Flat.FlowStep.Reg.mk`](../frontier/FlowStep.lean#L145) (private) | §23 |
| [`Flat.FlowStep.Reg.mk.noConfusion`](../frontier/FlowStep.lean#L145) (private) | §23 |
| [`Flat.FlowStep.Reg`](../frontier/FlowStep.lean#L145-L151) (private) | §23 |
| [`Flat.FlowStep.Reg.casesOn`](../frontier/FlowStep.lean#L145-L151) (private) | §23 |
| [`Flat.FlowStep.Reg.noConfusion`](../frontier/FlowStep.lean#L145-L151) (private) | §23 |
| [`Flat.FlowStep.Reg.rec`](../frontier/FlowStep.lean#L145-L151) (private) | §23 |
| [`Flat.FlowStep.Reg.recOn`](../frontier/FlowStep.lean#L145-L151) (private) | §23 |
| [`Flat.FlowStep.Reg.b`](../frontier/FlowStep.lean#L146) (private) | §23 |
| [`Flat.FlowStep.Reg.x`](../frontier/FlowStep.lean#L147) (private) | §23 |
| [`Flat.FlowStep.Reg.y`](../frontier/FlowStep.lean#L148) (private) | §23 |
| [`Flat.FlowStep.Reg.z`](../frontier/FlowStep.lean#L149) (private) | §23 |
| [`Flat.FlowStep.Reg.u`](../frontier/FlowStep.lean#L150) (private) | §23 |
| [`Flat.FlowStep.Reg.t`](../frontier/FlowStep.lean#L151) (private) | §23 |
| [`Flat.FlowStep.Reg.data`](../frontier/FlowStep.lean#L153) (private) | §23 |
| [`Flat.FlowStep.Reg.store`](../frontier/FlowStep.lean#L154-L155) (private) | §23 |
| [`Flat.FlowStep.Reg.put`](../frontier/FlowStep.lean#L157-L168) (private) | §23 |
| [`Flat.FlowStep.Reg.set`](../frontier/FlowStep.lean#L171-L176) (private) · [statement](../frontier/FlowStep.lean#L171-L172) · [proof](../frontier/FlowStep.lean#L173-L176) | §23 |
| [`Flat.FlowStep.Go`](../frontier/FlowStep.lean#L180-L181) (private) | §23 |
| [`Flat.FlowStep.here`](../frontier/FlowStep.lean#L185-L186) (private) · [statement](../frontier/FlowStep.lean#L185) · [proof](../frontier/FlowStep.lean#L186) | §23 |
| [`Flat.FlowStep.tick`](../frontier/FlowStep.lean#L188-L192) (private) · [statement](../frontier/FlowStep.lean#L188-L189) · [proof](../frontier/FlowStep.lean#L190-L192) | §23 |
| [`Flat.FlowStep.cons`](../frontier/FlowStep.lean#L194-L197) (private) · [statement](../frontier/FlowStep.lean#L194-L195) · [proof](../frontier/FlowStep.lean#L196-L197) | §23 |
| [`Flat.FlowStep.test`](../frontier/FlowStep.lean#L199-L203) (private) · [statement](../frontier/FlowStep.lean#L199-L200) · [proof](../frontier/FlowStep.lean#L201-L203) | §23 |
| [`Flat.FlowStep.miss`](../frontier/FlowStep.lean#L205-L209) (private) · [statement](../frontier/FlowStep.lean#L205-L206) · [proof](../frontier/FlowStep.lean#L207-L209) | §23 |
| [`Flat.FlowStep.jump`](../frontier/FlowStep.lean#L211-L213) (private) · [statement](../frontier/FlowStep.lean#L211-L212) · [proof](../frontier/FlowStep.lean#L213) | §23 |
| [`Flat.FlowStep.load`](../frontier/FlowStep.lean#L215-L220) (private) · [statement](../frontier/FlowStep.lean#L215-L217) · [proof](../frontier/FlowStep.lean#L218-L220) | §23 |
| [`Flat.FlowStep.copy`](../frontier/FlowStep.lean#L222-L226) (private) · [statement](../frontier/FlowStep.lean#L222-L224) · [proof](../frontier/FlowStep.lean#L225-L226) | §23 |
| [`Flat.FlowStep.alu`](../frontier/FlowStep.lean#L228-L233) (private) · [statement](../frontier/FlowStep.lean#L228-L231) · [proof](../frontier/FlowStep.lean#L232-L233) | §23 |
| [`Flat.FlowStep.save`](../frontier/FlowStep.lean#L235-L239) (private) · [statement](../frontier/FlowStep.lean#L235-L237) · [proof](../frontier/FlowStep.lean#L238-L239) | §23 |
| [`Flat.FlowStep.clear`](../frontier/FlowStep.lean#L241-L250) · [statement](../frontier/FlowStep.lean#L241-L242) · [proof](../frontier/FlowStep.lean#L243-L250) | [flowstep L26](flowstep.tex#L26), [flowstep L33](flowstep.tex#L33) |
| [`Flat.FlowStep.seed`](../frontier/FlowStep.lean#L252-L263) · [statement](../frontier/FlowStep.lean#L252-L253) · [proof](../frontier/FlowStep.lean#L254-L263) | [flowstep L26](flowstep.tex#L26), [flowstep L33](flowstep.tex#L33) |
| [`Flat.FlowStep.pop`](../frontier/FlowStep.lean#L265-L274) · [statement](../frontier/FlowStep.lean#L265-L266) · [proof](../frontier/FlowStep.lean#L267-L274) | [flowstep L26](flowstep.tex#L26), [flowstep L33](flowstep.tex#L33) |
| [`Flat.FlowStep.advance`](../frontier/FlowStep.lean#L280-L294) (private) · [statement](../frontier/FlowStep.lean#L280-L284) · [proof](../frontier/FlowStep.lean#L285-L294) | [flowstep L60](flowstep.tex#L60) |
| [`Flat.FlowStep.inspect`](../frontier/FlowStep.lean#L296-L304) (private) · [statement](../frontier/FlowStep.lean#L296-L298) · [proof](../frontier/FlowStep.lean#L299-L304) | §23 |
| [`Flat.FlowStep.forward`](../frontier/FlowStep.lean#L306-L311) (private) · [statement](../frontier/FlowStep.lean#L306-L308) · [proof](../frontier/FlowStep.lean#L309-L311) | §23 |
| [`Flat.FlowStep.discover`](../frontier/FlowStep.lean#L313-L320) (private) · [statement](../frontier/FlowStep.lean#L313-L314) · [proof](../frontier/FlowStep.lean#L315-L320) | [flowstep L74](flowstep.tex#L74) |
| [`Flat.FlowStep.skip`](../frontier/FlowStep.lean#L322-L347) · [statement](../frontier/FlowStep.lean#L322-L326) · [proof](../frontier/FlowStep.lean#L327-L347) | [flowstep L47](flowstep.tex#L47), [flowstep L57](flowstep.tex#L57) |
| [`Flat.FlowStep.fresh`](../frontier/FlowStep.lean#L349-L370) · [statement](../frontier/FlowStep.lean#L349-L354) · [proof](../frontier/FlowStep.lean#L355-L370) | [flowstep L47](flowstep.tex#L47), [flowstep L57](flowstep.tex#L57) |
| [`Flat.FlowStep.empty`](../frontier/FlowStep.lean#L372-L377) (private) · [statement](../frontier/FlowStep.lean#L372-L374) · [proof](../frontier/FlowStep.lean#L375-L377) | §23 |
| [`Flat.FlowStep.success`](../frontier/FlowStep.lean#L379-L384) · [statement](../frontier/FlowStep.lean#L379-L380) · [proof](../frontier/FlowStep.lean#L381-L384) | [flowstep L79](flowstep.tex#L79), [flowstep L86](flowstep.tex#L86) |
| [`Flat.FlowStep.failure`](../frontier/FlowStep.lean#L386-L393) · [statement](../frontier/FlowStep.lean#L386-L388) · [proof](../frontier/FlowStep.lean#L389-L393) | [flowstep L79](flowstep.tex#L79), [flowstep L86](flowstep.tex#L86) |
| [`Flat.FlowStep.augment`](../frontier/FlowStep.lean#L395-L405) · [statement](../frontier/FlowStep.lean#L395-L397) · [proof](../frontier/FlowStep.lean#L398-L405) | [flowstep L79](flowstep.tex#L79), [flowstep L86](flowstep.tex#L86) |
| [`Flat.FlowStep.back`](../frontier/FlowStep.lean#L407-L419) · [statement](../frontier/FlowStep.lean#L407-L409) · [proof](../frontier/FlowStep.lean#L410-L419) | [flowpath L34](flowpath.tex#L34), [flowstep L101](flowstep.tex#L101), [flowstep L108](flowstep.tex#L108) |
| [`Flat.FlowStep.beginSend`](../frontier/FlowStep.lean#L421-L429) · [statement](../frontier/FlowStep.lean#L421-L422) · [proof](../frontier/FlowStep.lean#L423-L429) | [flowpath L30](flowpath.tex#L30), [flowstep L101](flowstep.tex#L101), [flowstep L108](flowstep.tex#L108) |
| [`Flat.FlowStep.fetch`](../frontier/FlowStep.lean#L431-L442) (private) · [statement](../frontier/FlowStep.lean#L431-L434) · [proof](../frontier/FlowStep.lean#L435-L442) | §23 |
| [`Flat.FlowStep.send`](../frontier/FlowStep.lean#L444-L464) · [statement](../frontier/FlowStep.lean#L444-L446) · [proof](../frontier/FlowStep.lean#L447-L464) | [flowpath L64](flowpath.tex#L64), [flowstep L101](flowstep.tex#L101), [flowstep L108](flowstep.tex#L108) |
| [`Flat.FlowStep.restart`](../frontier/FlowStep.lean#L466-L471) · [statement](../frontier/FlowStep.lean#L466) · [proof](../frontier/FlowStep.lean#L467-L471) | [flowpath L43](flowpath.tex#L43), [flowstep L125](flowstep.tex#L125) |
| [`Flat.FlowStep.Tick.words`](../frontier/FlowStep.lean#L475-L478) · [statement](../frontier/FlowStep.lean#L475-L476) · [proof](../frontier/FlowStep.lean#L477-L478) | [flowstep L23](flowstep.tex#L23) |

### [FlowLive](../frontier/FlowLive.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowLive.Layout.mk`](../frontier/FlowLive.lean#L16) | §23 |
| [`Flat.FlowLive.Layout.mk.noConfusion`](../frontier/FlowLive.lean#L16) | §23 |
| [`Flat.FlowLive.Layout`](../frontier/FlowLive.lean#L16-L29) | [flowlive L3](flowlive.tex#L3) |
| [`Flat.FlowLive.Layout.casesOn`](../frontier/FlowLive.lean#L16-L29) | §23 |
| [`Flat.FlowLive.Layout.noConfusion`](../frontier/FlowLive.lean#L16-L29) | §23 |
| [`Flat.FlowLive.Layout.rec`](../frontier/FlowLive.lean#L16-L29) | §23 |
| [`Flat.FlowLive.Layout.recOn`](../frontier/FlowLive.lean#L16-L29) | §23 |
| [`Flat.FlowLive.Layout.g`](../frontier/FlowLive.lean#L17) | §23 |
| [`Flat.FlowLive.Layout.key`](../frontier/FlowLive.lean#L18) | §23 |
| [`Flat.FlowLive.Layout.addr`](../frontier/FlowLive.lean#L19) | §23 |
| [`Flat.FlowLive.Layout.vs`](../frontier/FlowLive.lean#L20) | §23 |
| [`Flat.FlowLive.Layout.L`](../frontier/FlowLive.lean#L21) | §23 |
| [`Flat.FlowLive.Layout.old`](../frontier/FlowLive.lean#L22) | §23 |
| [`Flat.FlowLive.Layout.i`](../frontier/FlowLive.lean#L23) | §23 |
| [`Flat.FlowLive.Layout.fb`](../frontier/FlowLive.lean#L24) | §23 |
| [`Flat.FlowLive.Layout.par`](../frontier/FlowLive.lean#L25) | §23 |
| [`Flat.FlowLive.Layout.head`](../frontier/FlowLive.lean#L26) | §23 |
| [`Flat.FlowLive.Layout.q`](../frontier/FlowLive.lean#L27) | §23 |
| [`Flat.FlowLive.Layout.stack`](../frontier/FlowLive.lean#L28) | §23 |
| [`Flat.FlowLive.Layout.w`](../frontier/FlowLive.lean#L29) | §23 |
| [`Flat.FlowLive.Layout.stop`](../frontier/FlowLive.lean#L33) | §23 |
| [`Flat.FlowLive.Layout.pool`](../frontier/FlowLive.lean#L34) | §23 |
| [`Flat.FlowLive.Layout.top`](../frontier/FlowLive.lean#L35) | §23 |
| [`Flat.FlowLive.Layout.ptr`](../frontier/FlowLive.lean#L36) | §23 |
| [`Flat.FlowLive.Layout.row`](../frontier/FlowLive.lean#L37) | §23 |
| [`Flat.FlowLive.Layout.arr`](../frontier/FlowLive.lean#L38) | §23 |
| [`Flat.FlowLive.Space.mk`](../frontier/FlowLive.lean#L40) | §23 |
| [`Flat.FlowLive.Space`](../frontier/FlowLive.lean#L40-L51) | [flowlive L3](flowlive.tex#L3), [flowpath L15](flowpath.tex#L15) |
| [`Flat.FlowLive.Space.casesOn`](../frontier/FlowLive.lean#L40-L51) | §23 |
| [`Flat.FlowLive.Space.rec`](../frontier/FlowLive.lean#L40-L51) | §23 |
| [`Flat.FlowLive.Space.recOn`](../frontier/FlowLive.lean#L40-L51) | §23 |
| [`Flat.FlowLive.Space.names`](../frontier/FlowLive.lean#L41) | §23 |
| [`Flat.FlowLive.Space.injective`](../frontier/FlowLive.lean#L42) | §23 |
| [`Flat.FlowLive.Space.range`](../frontier/FlowLive.lean#L43) | §23 |
| [`Flat.FlowLive.Space.nodes`](../frontier/FlowLive.lean#L44) | §23 |
| [`Flat.FlowLive.Space.first`](../frontier/FlowLive.lean#L45) | §23 |
| [`Flat.FlowLive.Space.values`](../frontier/FlowLive.lean#L46) | §23 |
| [`Flat.FlowLive.Space.parents`](../frontier/FlowLive.lean#L47) | §23 |
| [`Flat.FlowLive.Space.pos`](../frontier/FlowLive.lean#L48) | §23 |
| [`Flat.FlowLive.Space.cells`](../frontier/FlowLive.lean#L49) | §23 |
| [`Flat.FlowLive.Space.five`](../frontier/FlowLive.lean#L50) | §23 |
| [`Flat.FlowLive.Space.fit`](../frontier/FlowLive.lean#L51) | §23 |
| [`Flat.FlowLive.Frame`](../frontier/FlowLive.lean#L53-L55) | [flowlive L19](flowlive.tex#L19) |
| [`Flat.FlowLive.ParentWord`](../frontier/FlowLive.lean#L57-L60) | [flowpath L3](flowpath.tex#L3) |
| [`Flat.FlowLive.PendingAt`](../frontier/FlowLive.lean#L62-L64) | [flowlive L46](flowlive.tex#L46) |
| [`Flat.FlowLive.PathAt`](../frontier/FlowLive.lean#L66-L68) | [flowpath L3](flowpath.tex#L3) |
| [`Flat.FlowLive.Marked`](../frontier/FlowLive.lean#L70-L71) | §23 |
| [`Flat.FlowLive.PhaseAt`](../frontier/FlowLive.lean#L73-L79) | [flowlive L46](flowlive.tex#L46) |
| [`Flat.FlowLive.Live.mk`](../frontier/FlowLive.lean#L81) | §23 |
| [`Flat.FlowLive.Live`](../frontier/FlowLive.lean#L81-L85) | [flowlive L19](flowlive.tex#L19), [flowpath L16](flowpath.tex#L16) |
| [`Flat.FlowLive.Live.casesOn`](../frontier/FlowLive.lean#L81-L85) | §23 |
| [`Flat.FlowLive.Live.rec`](../frontier/FlowLive.lean#L81-L85) | §23 |
| [`Flat.FlowLive.Live.recOn`](../frontier/FlowLive.lean#L81-L85) | §23 |
| [`Flat.FlowLive.Live.frame`](../frontier/FlowLive.lean#L82) | §23 |
| [`Flat.FlowLive.Live.rows`](../frontier/FlowLive.lean#L83) | §23 |
| [`Flat.FlowLive.Live.flow`](../frontier/FlowLive.lean#L84) | §23 |
| [`Flat.FlowLive.Live.phase`](../frontier/FlowLive.lean#L85) | §23 |
| [`Flat.FlowLive.Frame.refl`](../frontier/FlowLive.lean#L90) · [statement](../frontier/FlowLive.lean#L90) · [proof](../frontier/FlowLive.lean#L90) | §23 |
| [`Flat.FlowLive.Frame.trans`](../frontier/FlowLive.lean#L91-L92) · [statement](../frontier/FlowLive.lean#L91) · [proof](../frontier/FlowLive.lean#L92) | §23 |
| [`Flat.FlowLive.Space.head_at`](../frontier/FlowLive.lean#L94-L100) · [statement](../frontier/FlowLive.lean#L94-L95) · [proof](../frontier/FlowLive.lean#L96-L100) | [flowlive L32](flowlive.tex#L32), [flowlive L38](flowlive.tex#L38) |
| [`Flat.FlowLive.Space.cell`](../frontier/FlowLive.lean#L102-L111) · [statement](../frontier/FlowLive.lean#L102-L103) · [proof](../frontier/FlowLive.lean#L104-L111) | [flowlive L32](flowlive.tex#L32), [flowlive L38](flowlive.tex#L38), [flowpath L32](flowpath.tex#L32) |
| [`Flat.FlowLive.Space.parent_zero`](../frontier/FlowLive.lean#L113-L120) · [statement](../frontier/FlowLive.lean#L113) · [proof](../frontier/FlowLive.lean#L114-L120) | [flowcall L53](flowcall.tex#L53), [flowlive L52](flowlive.tex#L52) |
| [`Flat.FlowLive.PendingAt.frame`](../frontier/FlowLive.lean#L122-L130) · [statement](../frontier/FlowLive.lean#L122-L123) · [proof](../frontier/FlowLive.lean#L124-L130) | [flowlive L68](flowlive.tex#L68), [flowlive L76](flowlive.tex#L76) |
| [`Flat.FlowLive.PathAt.frame`](../frontier/FlowLive.lean#L132-L140) · [statement](../frontier/FlowLive.lean#L132-L133) · [proof](../frontier/FlowLive.lean#L134-L140) | [flowlive L68](flowlive.tex#L68), [flowlive L76](flowlive.tex#L76) |

### [FlowSim](../frontier/FlowSim.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowLive.pc`](../frontier/FlowSim.lean#L14-L19) | §23 |
| [`Flat.FlowLive.depth`](../frontier/FlowSim.lean#L21-L24) | §23 |
| [`Flat.FlowLive.cursor`](../frontier/FlowSim.lean#L26-L28) | §23 |
| [`Flat.FlowLive.vertex`](../frontier/FlowSim.lean#L30-L32) | §23 |
| [`Flat.FlowLive.bank`](../frontier/FlowSim.lean#L34-L36) | [flowlive L84](flowlive.tex#L84) |
| [`Flat.FlowLive.Sim`](../frontier/FlowSim.lean#L38-L39) | [flowlive L84](flowlive.tex#L84) |
| [`Flat.FlowLive.Space.limits`](../frontier/FlowSim.lean#L41-L44) · [statement](../frontier/FlowSim.lean#L41-L43) · [proof](../frontier/FlowSim.lean#L44) | §23 |
| [`Flat.FlowLive.Space.fitHead`](../frontier/FlowSim.lean#L46-L49) · [statement](../frontier/FlowSim.lean#L46) · [proof](../frontier/FlowSim.lean#L47-L49) | [flowscan L38](flowscan.tex#L38) |
| [`Flat.FlowLive.Space.fitParent`](../frontier/FlowSim.lean#L51-L54) · [statement](../frontier/FlowSim.lean#L51) · [proof](../frontier/FlowSim.lean#L52-L54) | [flowscan L39](flowscan.tex#L39) |
| [`Flat.FlowLive.Space.location`](../frontier/FlowSim.lean#L56-L61) · [statement](../frontier/FlowSim.lean#L56-L57) · [proof](../frontier/FlowSim.lean#L58-L61) | §23 |
| [`Flat.FlowLive.Space.parWrite`](../frontier/FlowSim.lean#L63-L68) · [statement](../frontier/FlowSim.lean#L63-L64) · [proof](../frontier/FlowSim.lean#L65-L68) | §23 |
| [`Flat.FlowLive.Space.flowWrite`](../frontier/FlowSim.lean#L70-L75) · [statement](../frontier/FlowSim.lean#L70-L71) · [proof](../frontier/FlowSim.lean#L72-L75) | §23 |
| [`Flat.FlowLive.Space.stackWrite`](../frontier/FlowSim.lean#L77-L81) · [statement](../frontier/FlowSim.lean#L77-L78) · [proof](../frontier/FlowSim.lean#L79-L81) | §23 |
| [`Flat.FlowLive.Space.marked`](../frontier/FlowSim.lean#L83-L88) · [statement](../frontier/FlowSim.lean#L83-L84) · [proof](../frontier/FlowSim.lean#L85-L88) | §23 |
| [`Flat.FlowLive.Space.setMark`](../frontier/FlowSim.lean#L92-L99) · [statement](../frontier/FlowSim.lean#L92-L93) · [proof](../frontier/FlowSim.lean#L94-L99) | [flowlive L68](flowlive.tex#L68), [flowlive L76](flowlive.tex#L76) |

### [FlowScan](../frontier/FlowScan.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowLive.put`](../frontier/FlowScan.lean#L14-L15) | §23 |
| [`Flat.FlowLive.push`](../frontier/FlowScan.lean#L17-L41) (private) · [statement](../frontier/FlowScan.lean#L17-L23) · [proof](../frontier/FlowScan.lean#L24-L41) | [flowscan L33](flowscan.tex#L33) |
| [`Flat.FlowLive.advance`](../frontier/FlowScan.lean#L44-L60) (private) · [statement](../frontier/FlowScan.lean#L44-L47) · [proof](../frontier/FlowScan.lean#L48-L60) | [flowscan L59](flowscan.tex#L59) |
| [`Flat.FlowLive.ready`](../frontier/FlowScan.lean#L63-L73) (private) · [statement](../frontier/FlowScan.lean#L63-L66) · [proof](../frontier/FlowScan.lean#L67-L73) | [flowscan L68](flowscan.tex#L68) |
| [`Flat.FlowLive.clearSim`](../frontier/FlowScan.lean#L77-L132) · [statement](../frontier/FlowScan.lean#L77-L80) · [proof](../frontier/FlowScan.lean#L81-L132) | [flowscan L12](flowscan.tex#L12), [flowscan L17](flowscan.tex#L17) |
| [`Flat.FlowLive.rowSim`](../frontier/FlowScan.lean#L134-L201) (private) · [statement](../frontier/FlowScan.lean#L134-L138) · [proof](../frontier/FlowScan.lean#L139-L201) | [flowscan L51](flowscan.tex#L51) |
| [`Flat.FlowLive.scanSim`](../frontier/FlowScan.lean#L203-L227) · [statement](../frontier/FlowScan.lean#L203-L208) · [proof](../frontier/FlowScan.lean#L209-L227) | [flowscan L43](flowscan.tex#L43), [flowscan L49](flowscan.tex#L49) |

### [FlowPath](../frontier/FlowPath.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowLive.pushPath`](../frontier/FlowPath.lean#L21-L35) (private) · [statement](../frontier/FlowPath.lean#L21-L23) · [proof](../frontier/FlowPath.lean#L24-L35) | [flowpath L38](flowpath.tex#L38) |
| [`Flat.FlowLive.restartLive`](../frontier/FlowPath.lean#L38-L48) (private) · [statement](../frontier/FlowPath.lean#L38-L39) · [proof](../frontier/FlowPath.lean#L40-L48) | [flowpath L46](flowpath.tex#L46) |
| [`Flat.FlowLive.updateFlow`](../frontier/FlowPath.lean#L50-L69) (private) · [statement](../frontier/FlowPath.lean#L50-L53) · [proof](../frontier/FlowPath.lean#L54-L69) | [flowpath L62](flowpath.tex#L62) |
| [`Flat.FlowLive.backMemory`](../frontier/FlowPath.lean#L71-L76) (private) · [statement](../frontier/FlowPath.lean#L71-L74) · [proof](../frontier/FlowPath.lean#L75-L76) | §23 |
| [`Flat.FlowLive.amount`](../frontier/FlowPath.lean#L78-L79) (private) | §23 |
| [`Flat.FlowLive.value_eq`](../frontier/FlowPath.lean#L81-L86) (private) · [statement](../frontier/FlowPath.lean#L81-L82) · [proof](../frontier/FlowPath.lean#L83-L86) | [flowpath L53](flowpath.tex#L53) |
| [`Flat.FlowLive.sendMemory`](../frontier/FlowPath.lean#L88-L95) (private) · [statement](../frontier/FlowPath.lean#L88-L91) · [proof](../frontier/FlowPath.lean#L92-L95) | §23 |
| [`Flat.FlowLive.backSim`](../frontier/FlowPath.lean#L99-L133) · [statement](../frontier/FlowPath.lean#L99-L102) · [proof](../frontier/FlowPath.lean#L103-L133) | [flowpath L14](flowpath.tex#L14), [flowpath L25](flowpath.tex#L25) |
| [`Flat.FlowLive.sendSim`](../frontier/FlowPath.lean#L135-L173) · [statement](../frontier/FlowPath.lean#L135-L139) · [proof](../frontier/FlowPath.lean#L140-L173) | [flowpath L14](flowpath.tex#L14), [flowpath L25](flowpath.tex#L25) |

### [FlowRun](../frontier/FlowRun.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowLive.config`](../frontier/FlowRun.lean#L21-L22) | [flowrun L3](flowrun.tex#L3) |
| [`Flat.FlowLive.simulate`](../frontier/FlowRun.lean#L26-L38) · [statement](../frontier/FlowRun.lean#L26-L30) · [proof](../frontier/FlowRun.lean#L31-L38) | [flowrun L12](flowrun.tex#L12), [flowrun L21](flowrun.tex#L21) |
| [`Flat.FlowLive.iterate`](../frontier/FlowRun.lean#L40-L55) · [statement](../frontier/FlowRun.lean#L40-L45) · [proof](../frontier/FlowRun.lean#L46-L55) | [flowrun L12](flowrun.tex#L12), [flowrun L21](flowrun.tex#L21) |
| [`Flat.FlowLive.beginRun`](../frontier/FlowRun.lean#L58-L75) · [statement](../frontier/FlowRun.lean#L58-L62) · [proof](../frontier/FlowRun.lean#L63-L75) | [flowrun L41](flowrun.tex#L41), [flowrun L57](flowrun.tex#L57) |
| [`Flat.FlowLive.entry`](../frontier/FlowRun.lean#L77-L78) | [flowrun L49](flowrun.tex#L49) |
| [`Flat.FlowLive.cost`](../frontier/FlowRun.lean#L80) | §23 |
| [`Flat.FlowLive.Done.mk`](../frontier/FlowRun.lean#L82) | §23 |
| [`Flat.FlowLive.Done`](../frontier/FlowRun.lean#L82-L89) | §23 |
| [`Flat.FlowLive.Done.casesOn`](../frontier/FlowRun.lean#L82-L89) | §23 |
| [`Flat.FlowLive.Done.rec`](../frontier/FlowRun.lean#L82-L89) | §23 |
| [`Flat.FlowLive.Done.recOn`](../frontier/FlowRun.lean#L82-L89) | §23 |
| [`Flat.FlowLive.Done.words`](../frontier/FlowRun.lean#L84) | §23 |
| [`Flat.FlowLive.Done.live`](../frontier/FlowRun.lean#L85) | §23 |
| [`Flat.FlowLive.Done.initial`](../frontier/FlowRun.lean#L86) | §23 |
| [`Flat.FlowLive.Done.trace`](../frontier/FlowRun.lean#L87) | §23 |
| [`Flat.FlowLive.execute`](../frontier/FlowRun.lean#L91-L105) · [statement](../frontier/FlowRun.lean#L91-L96) · [proof](../frontier/FlowRun.lean#L97-L105) | [flowrun L41](flowrun.tex#L41), [flowrun L57](flowrun.tex#L57) |

### [FlowCall](../frontier/FlowCall.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowCall.cost`](../frontier/FlowCall.lean#L21-L22) | §23 |
| [`Flat.FlowCall.cost_eq`](../frontier/FlowCall.lean#L24-L27) · [statement](../frontier/FlowCall.lean#L24-L25) · [proof](../frontier/FlowCall.lean#L26-L27) | [flowcall L63](flowcall.tex#L63), [flowcall L69](flowcall.tex#L69) |
| [`Flat.FlowCall.cost_le`](../frontier/FlowCall.lean#L29-L34) · [statement](../frontier/FlowCall.lean#L29-L30) · [proof](../frontier/FlowCall.lean#L31-L34) | [flowcall L63](flowcall.tex#L63), [flowcall L69](flowcall.tex#L69) |
| [`Flat.FlowCall.layout`](../frontier/FlowCall.lean#L39-L41) | [flowcall L3](flowcall.tex#L3) |
| [`Flat.FlowCall.Computed.mk`](../frontier/FlowCall.lean#L43) | §23 |
| [`Flat.FlowCall.Computed`](../frontier/FlowCall.lean#L43-L51) | [flowcall L3](flowcall.tex#L3) |
| [`Flat.FlowCall.Computed.casesOn`](../frontier/FlowCall.lean#L43-L51) | §23 |
| [`Flat.FlowCall.Computed.rec`](../frontier/FlowCall.lean#L43-L51) | §23 |
| [`Flat.FlowCall.Computed.recOn`](../frontier/FlowCall.lean#L43-L51) | §23 |
| [`Flat.FlowCall.Computed.words`](../frontier/FlowCall.lean#L45) | §23 |
| [`Flat.FlowCall.Computed.flow`](../frontier/FlowCall.lean#L46) | §23 |
| [`Flat.FlowCall.Computed.marks`](../frontier/FlowCall.lean#L47) | §23 |
| [`Flat.FlowCall.Computed.frame`](../frontier/FlowCall.lean#L48) | §23 |
| [`Flat.FlowCall.Computed.trace`](../frontier/FlowCall.lean#L50) | §23 |
| [`Flat.FlowCall.Computed.halt`](../frontier/FlowCall.lean#L53-L62) · [statement](../frontier/FlowCall.lean#L53-L58) · [proof](../frontier/FlowCall.lean#L59-L62) | [flowcall L13](flowcall.tex#L13), [flowcall L34](flowcall.tex#L34) |
| [`Flat.FlowCall.execute`](../frontier/FlowCall.lean#L64-L100) · [statement](../frontier/FlowCall.lean#L64-L72) · [proof](../frontier/FlowCall.lean#L73-L100) | [flowcall L13](flowcall.tex#L13), [flowcall L34](flowcall.tex#L34) |

### [FlowReverse](../frontier/FlowReverse.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowReverse.zeroCost`](../frontier/FlowReverse.lean#L20) | §23 |
| [`Flat.FlowReverse.zeroCost_eq`](../frontier/FlowReverse.lean#L22-L24) · [statement](../frontier/FlowReverse.lean#L22) · [proof](../frontier/FlowReverse.lean#L23-L24) | [flowreverse L44](flowreverse.tex#L44), [flowreverse L51](flowreverse.tex#L51) |
| [`Flat.FlowReverse.Zeroed.mk`](../frontier/FlowReverse.lean#L26) | §23 |
| [`Flat.FlowReverse.Zeroed`](../frontier/FlowReverse.lean#L26-L30) | §23 |
| [`Flat.FlowReverse.Zeroed.casesOn`](../frontier/FlowReverse.lean#L26-L30) | §23 |
| [`Flat.FlowReverse.Zeroed.rec`](../frontier/FlowReverse.lean#L26-L30) | §23 |
| [`Flat.FlowReverse.Zeroed.recOn`](../frontier/FlowReverse.lean#L26-L30) | §23 |
| [`Flat.FlowReverse.Zeroed.words`](../frontier/FlowReverse.lean#L27) | §23 |
| [`Flat.FlowReverse.Zeroed.frame`](../frontier/FlowReverse.lean#L28) | §23 |
| [`Flat.FlowReverse.Zeroed.flow`](../frontier/FlowReverse.lean#L29) | §23 |
| [`Flat.FlowReverse.Zeroed.cleared`](../frontier/FlowReverse.lean#L30) | §23 |
| [`Flat.FlowReverse.Zeroed.halt`](../frontier/FlowReverse.lean#L32-L34) · [statement](../frontier/FlowReverse.lean#L32-L34) · [proof](../frontier/FlowReverse.lean#L34) | [flowreverse L44](flowreverse.tex#L44), [flowreverse L51](flowreverse.tex#L51) |
| [`Flat.FlowReverse.zero`](../frontier/FlowReverse.lean#L36-L43) · [statement](../frontier/FlowReverse.lean#L36-L37) · [proof](../frontier/FlowReverse.lean#L38-L43) | [flowreverse L44](flowreverse.tex#L44), [flowreverse L51](flowreverse.tex#L51), [netflow L53](netflow.tex#L53) |
| [`Flat.FlowReverse.program`](../frontier/FlowReverse.lean#L48-L56) | [flowreverse L3](flowreverse.tex#L3) |
| [`Flat.FlowReverse.fixed`](../frontier/FlowReverse.lean#L58-L61) · [statement](../frontier/FlowReverse.lean#L58) · [proof](../frontier/FlowReverse.lean#L59-L61) | [flowreverse L22](flowreverse.tex#L22) |
| [`Flat.FlowReverse.Bank.mk`](../frontier/FlowReverse.lean#L63) | §23 |
| [`Flat.FlowReverse.Bank.mk.noConfusion`](../frontier/FlowReverse.lean#L63) | §23 |
| [`Flat.FlowReverse.Bank`](../frontier/FlowReverse.lean#L63-L71) | §23 |
| [`Flat.FlowReverse.Bank.casesOn`](../frontier/FlowReverse.lean#L63-L71) | §23 |
| [`Flat.FlowReverse.Bank.noConfusion`](../frontier/FlowReverse.lean#L63-L71) | §23 |
| [`Flat.FlowReverse.Bank.rec`](../frontier/FlowReverse.lean#L63-L71) | §23 |
| [`Flat.FlowReverse.Bank.recOn`](../frontier/FlowReverse.lean#L63-L71) | §23 |
| [`Flat.FlowReverse.Bank.mem`](../frontier/FlowReverse.lean#L64) | §23 |
| [`Flat.FlowReverse.Bank.i`](../frontier/FlowReverse.lean#L65) | §23 |
| [`Flat.FlowReverse.Bank.e`](../frontier/FlowReverse.lean#L66) | §23 |
| [`Flat.FlowReverse.Bank.j`](../frontier/FlowReverse.lean#L67) | §23 |
| [`Flat.FlowReverse.Bank.one`](../frontier/FlowReverse.lean#L68) | §23 |
| [`Flat.FlowReverse.Bank.u`](../frontier/FlowReverse.lean#L69) | §23 |
| [`Flat.FlowReverse.Bank.v`](../frontier/FlowReverse.lean#L70) | §23 |
| [`Flat.FlowReverse.Bank.k`](../frontier/FlowReverse.lean#L71) | §23 |
| [`Flat.FlowReverse.Bank.data`](../frontier/FlowReverse.lean#L73-L74) | §23 |
| [`Flat.FlowReverse.Bank.put`](../frontier/FlowReverse.lean#L76-L84) (private) | §23 |
| [`Flat.FlowReverse.Bank.set`](../frontier/FlowReverse.lean#L86-L89) (private) · [statement](../frontier/FlowReverse.lean#L86) · [proof](../frontier/FlowReverse.lean#L87-L89) | §23 |
| [`Flat.FlowReverse.Run`](../frontier/FlowReverse.lean#L91-L92) | §23 |
| [`Flat.FlowReverse.load`](../frontier/FlowReverse.lean#L96-L100) (private) · [statement](../frontier/FlowReverse.lean#L96-L97) · [proof](../frontier/FlowReverse.lean#L98-L100) | §23 |
| [`Flat.FlowReverse.inc`](../frontier/FlowReverse.lean#L102-L107) (private) · [statement](../frontier/FlowReverse.lean#L102-L104) · [proof](../frontier/FlowReverse.lean#L105-L107) | §23 |
| [`Flat.FlowReverse.save`](../frontier/FlowReverse.lean#L109-L114) (private) · [statement](../frontier/FlowReverse.lean#L109-L112) · [proof](../frontier/FlowReverse.lean#L113-L114) | §23 |
| [`Flat.FlowReverse.triple`](../frontier/FlowReverse.lean#L116-L117) (private) | §23 |
| [`Flat.FlowReverse.store`](../frontier/FlowReverse.lean#L119-L126) (private) · [statement](../frontier/FlowReverse.lean#L119) · [proof](../frontier/FlowReverse.lean#L120-L126) | §23 |
| [`Flat.FlowReverse.tick`](../frontier/FlowReverse.lean#L128-L151) (private) · [statement](../frontier/FlowReverse.lean#L128-L130) · [proof](../frontier/FlowReverse.lean#L131-L151) | §23 |
| [`Flat.FlowReverse.scan`](../frontier/FlowReverse.lean#L153-L184) (private) · [statement](../frontier/FlowReverse.lean#L153-L157) · [proof](../frontier/FlowReverse.lean#L158-L184) | §23 |
| [`Flat.FlowReverse.entry`](../frontier/FlowReverse.lean#L186-L187) | [flowreverse L3](flowreverse.tex#L3) |
| [`Flat.FlowReverse.cost`](../frontier/FlowReverse.lean#L189) | §23 |
| [`Flat.FlowReverse.cost_le`](../frontier/FlowReverse.lean#L191-L193) · [statement](../frontier/FlowReverse.lean#L191) · [proof](../frontier/FlowReverse.lean#L192-L193) | §23 |
| [`Flat.FlowReverse.Built.mk`](../frontier/FlowReverse.lean#L195) | §23 |
| [`Flat.FlowReverse.Built`](../frontier/FlowReverse.lean#L195-L203) | §23 |
| [`Flat.FlowReverse.Built.casesOn`](../frontier/FlowReverse.lean#L195-L203) | §23 |
| [`Flat.FlowReverse.Built.rec`](../frontier/FlowReverse.lean#L195-L203) | §23 |
| [`Flat.FlowReverse.Built.recOn`](../frontier/FlowReverse.lean#L195-L203) | §23 |
| [`Flat.FlowReverse.Built.words`](../frontier/FlowReverse.lean#L197) | §23 |
| [`Flat.FlowReverse.Built.frame`](../frontier/FlowReverse.lean#L198) | §23 |
| [`Flat.FlowReverse.Built.records`](../frontier/FlowReverse.lean#L199) | §23 |
| [`Flat.FlowReverse.Built.original`](../frontier/FlowReverse.lean#L200) | §23 |
| [`Flat.FlowReverse.Built.start`](../frontier/FlowReverse.lean#L201) | §23 |
| [`Flat.FlowReverse.Built.trace`](../frontier/FlowReverse.lean#L202) | §23 |
| [`Flat.FlowReverse.Built.halt`](../frontier/FlowReverse.lean#L205-L208) · [statement](../frontier/FlowReverse.lean#L205-L206) · [proof](../frontier/FlowReverse.lean#L207-L208) | [flowreverse L11](flowreverse.tex#L11), [flowreverse L20](flowreverse.tex#L20) |
| [`Flat.FlowReverse.Built.bounded`](../frontier/FlowReverse.lean#L210-L211) · [statement](../frontier/FlowReverse.lean#L210-L211) · [proof](../frontier/FlowReverse.lean#L211) | [flowreverse L39](flowreverse.tex#L39) |
| [`Flat.FlowReverse.execute`](../frontier/FlowReverse.lean#L213-L234) · [statement](../frontier/FlowReverse.lean#L213-L215) · [proof](../frontier/FlowReverse.lean#L216-L234) | [flowreverse L11](flowreverse.tex#L11), [flowreverse L20](flowreverse.tex#L20) |

### [FlowFee](../frontier/FlowFee.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.FlowFee.one`](../frontier/FlowFee.lean#L20-L21) | [flowfee L3](flowfee.tex#L3) |
| [`Flat.FlowFee.one_eq`](../frontier/FlowFee.lean#L23-L26) · [statement](../frontier/FlowFee.lean#L23-L24) · [proof](../frontier/FlowFee.lean#L25-L26) | [flowfee L56](flowfee.tex#L56) |
| [`Flat.FlowFee.build_eq`](../frontier/FlowFee.lean#L28-L31) · [statement](../frontier/FlowFee.lean#L28-L29) · [proof](../frontier/FlowFee.lean#L30-L31) | [flowfee L50](flowfee.tex#L50) |
| [`Flat.FlowFee.charge`](../frontier/FlowFee.lean#L36-L40) | [flowfee L3](flowfee.tex#L3) |
| [`Flat.FlowFee.time_eq`](../frontier/FlowFee.lean#L44-L62) · [statement](../frontier/FlowFee.lean#L44-L50) · [proof](../frontier/FlowFee.lean#L51-L62) | [flowfee L16](flowfee.tex#L16), [flowfee L37](flowfee.tex#L37) |
| [`Flat.FlowFee.charge_eq`](../frontier/FlowFee.lean#L66-L74) · [statement](../frontier/FlowFee.lean#L66-L72) · [proof](../frontier/FlowFee.lean#L73-L74) | [flowfee L16](flowfee.tex#L16), [flowfee L37](flowfee.tex#L37) |
| [`Flat.FlowFee.charge_le_thirty`](../frontier/FlowFee.lean#L76-L79) · [statement](../frontier/FlowFee.lean#L76-L77) · [proof](../frontier/FlowFee.lean#L78-L79) | [flowfee L64](flowfee.tex#L64), [flowfee L69](flowfee.tex#L69), [rootquery L66](rootquery.tex#L66) |
| [`Flat.FlowFee.charge_le`](../frontier/FlowFee.lean#L81-L83) · [statement](../frontier/FlowFee.lean#L81-L82) · [proof](../frontier/FlowFee.lean#L83) | [flowfee L64](flowfee.tex#L64), [flowfee L69](flowfee.tex#L69) |

### [NetFlow](../frontier/NetFlow.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.NetFlow.trip`](../frontier/NetFlow.lean#L26-L29) | §23 |
| [`Flat.NetFlow.diag`](../frontier/NetFlow.lean#L31-L32) | §23 |
| [`Flat.NetFlow.Tables.mk`](../frontier/NetFlow.lean#L34) | §23 |
| [`Flat.NetFlow.Tables`](../frontier/NetFlow.lean#L34-L37) | [netflow L3](netflow.tex#L3) |
| [`Flat.NetFlow.Tables.casesOn`](../frontier/NetFlow.lean#L34-L37) | §23 |
| [`Flat.NetFlow.Tables.rec`](../frontier/NetFlow.lean#L34-L37) | §23 |
| [`Flat.NetFlow.Tables.recOn`](../frontier/NetFlow.lean#L34-L37) | §23 |
| [`Flat.NetFlow.Tables.flow`](../frontier/NetFlow.lean#L35) | §23 |
| [`Flat.NetFlow.Tables.src`](../frontier/NetFlow.lean#L36) | §23 |
| [`Flat.NetFlow.Tables.dst`](../frontier/NetFlow.lean#L37) | §23 |
| [`Flat.NetFlow.Forward.mk`](../frontier/NetFlow.lean#L39) | §23 |
| [`Flat.NetFlow.Forward`](../frontier/NetFlow.lean#L39-L46) | [netflow L3](netflow.tex#L3) |
| [`Flat.NetFlow.Forward.casesOn`](../frontier/NetFlow.lean#L39-L46) | §23 |
| [`Flat.NetFlow.Forward.rec`](../frontier/NetFlow.lean#L39-L46) | §23 |
| [`Flat.NetFlow.Forward.recOn`](../frontier/NetFlow.lean#L39-L46) | §23 |
| [`Flat.NetFlow.Forward.result`](../frontier/NetFlow.lean#L42) | §23 |
| [`Flat.NetFlow.Forward.calls`](../frontier/NetFlow.lean#L43) | §23 |
| [`Flat.NetFlow.Backward.mk`](../frontier/NetFlow.lean#L48) | §23 |
| [`Flat.NetFlow.Backward`](../frontier/NetFlow.lean#L48-L56) | [netflow L3](netflow.tex#L3) |
| [`Flat.NetFlow.Backward.casesOn`](../frontier/NetFlow.lean#L48-L56) | §23 |
| [`Flat.NetFlow.Backward.rec`](../frontier/NetFlow.lean#L48-L56) | §23 |
| [`Flat.NetFlow.Backward.recOn`](../frontier/NetFlow.lean#L48-L56) | §23 |
| [`Flat.NetFlow.Backward.calls`](../frontier/NetFlow.lean#L50) | §23 |
| [`Flat.NetFlow.Computed.mk`](../frontier/NetFlow.lean#L58) | §23 |
| [`Flat.NetFlow.Computed`](../frontier/NetFlow.lean#L58-L69) | §23 |
| [`Flat.NetFlow.Computed.casesOn`](../frontier/NetFlow.lean#L58-L69) | §23 |
| [`Flat.NetFlow.Computed.rec`](../frontier/NetFlow.lean#L58-L69) | §23 |
| [`Flat.NetFlow.Computed.recOn`](../frontier/NetFlow.lean#L58-L69) | §23 |
| [`Flat.NetFlow.Computed.words`](../frontier/NetFlow.lean#L60) | §23 |
| [`Flat.NetFlow.Computed.graph`](../frontier/NetFlow.lean#L61) | §23 |
| [`Flat.NetFlow.Computed.keep`](../frontier/NetFlow.lean#L62) | §23 |
| [`Flat.NetFlow.Computed.nodes`](../frontier/NetFlow.lean#L63) | §23 |
| [`Flat.NetFlow.Computed.wires`](../frontier/NetFlow.lean#L64) | §23 |
| [`Flat.NetFlow.Computed.payload`](../frontier/NetFlow.lean#L65) | §23 |
| [`Flat.NetFlow.Computed.trace`](../frontier/NetFlow.lean#L66) | §23 |
| [`Flat.NetFlow.preserve`](../frontier/NetFlow.lean#L72-L90) (private) · [statement](../frontier/NetFlow.lean#L72-L76) · [proof](../frontier/NetFlow.lean#L77-L90) | [netflow L37](netflow.tex#L37) |
| [`Flat.NetFlow.execute`](../frontier/NetFlow.lean#L92-L159) · [statement](../frontier/NetFlow.lean#L92-L94) · [proof](../frontier/NetFlow.lean#L95-L159) | [netflow L24](netflow.tex#L24), [netflow L37](netflow.tex#L37), [rootquery L30](rootquery.tex#L30) |

### [ResidualEdges](../frontier/ResidualEdges.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.ResidualEdges.orientations`](../frontier/ResidualEdges.lean#L18-L20) | [residualedges L3](residualedges.tex#L3) |
| [`Flat.ResidualEdges.edges`](../frontier/ResidualEdges.lean#L22-L23) | [residualedges L3](residualedges.tex#L3) |
| [`Flat.ResidualEdges.length_le`](../frontier/ResidualEdges.lean#L25-L35) · [statement](../frontier/ResidualEdges.lean#L25-L26) · [proof](../frontier/ResidualEdges.lean#L27-L35) | [residualedges L12](residualedges.tex#L12), [residualedges L19](residualedges.tex#L19) |
| [`Flat.ResidualEdges.fold`](../frontier/ResidualEdges.lean#L37-L47) · [statement](../frontier/ResidualEdges.lean#L37-L40) · [proof](../frontier/ResidualEdges.lean#L41-L47) | §23 |
| [`Flat.ResidualEdges.tables`](../frontier/ResidualEdges.lean#L49-L51) · [statement](../frontier/ResidualEdges.lean#L49-L51) · [proof](../frontier/ResidualEdges.lean#L51) | [residual L34](residual.tex#L34), [residualedges L12](residualedges.tex#L12), [residualedges L19](residualedges.tex#L19) |
| [`Flat.ResidualEdges.program`](../frontier/ResidualEdges.lean#L57-L67) | §23 |
| [`Flat.ResidualEdges.fixed`](../frontier/ResidualEdges.lean#L69-L72) · [statement](../frontier/ResidualEdges.lean#L69) · [proof](../frontier/ResidualEdges.lean#L70-L72) | [residualedges L44](residualedges.tex#L44) |
| [`Flat.ResidualEdges.Bank.mk`](../frontier/ResidualEdges.lean#L74) | §23 |
| [`Flat.ResidualEdges.Bank.mk.noConfusion`](../frontier/ResidualEdges.lean#L74) | §23 |
| [`Flat.ResidualEdges.Bank`](../frontier/ResidualEdges.lean#L74-L84) | §23 |
| [`Flat.ResidualEdges.Bank.casesOn`](../frontier/ResidualEdges.lean#L74-L84) | §23 |
| [`Flat.ResidualEdges.Bank.noConfusion`](../frontier/ResidualEdges.lean#L74-L84) | §23 |
| [`Flat.ResidualEdges.Bank.rec`](../frontier/ResidualEdges.lean#L74-L84) | §23 |
| [`Flat.ResidualEdges.Bank.recOn`](../frontier/ResidualEdges.lean#L74-L84) | §23 |
| [`Flat.ResidualEdges.Bank.mem`](../frontier/ResidualEdges.lean#L75) | §23 |
| [`Flat.ResidualEdges.Bank.i`](../frontier/ResidualEdges.lean#L76) | §23 |
| [`Flat.ResidualEdges.Bank.e`](../frontier/ResidualEdges.lean#L77) | §23 |
| [`Flat.ResidualEdges.Bank.l`](../frontier/ResidualEdges.lean#L78) | §23 |
| [`Flat.ResidualEdges.Bank.j`](../frontier/ResidualEdges.lean#L79) | §23 |
| [`Flat.ResidualEdges.Bank.one`](../frontier/ResidualEdges.lean#L80) | §23 |
| [`Flat.ResidualEdges.Bank.u`](../frontier/ResidualEdges.lean#L81) | §23 |
| [`Flat.ResidualEdges.Bank.v`](../frontier/ResidualEdges.lean#L82) | §23 |
| [`Flat.ResidualEdges.Bank.cap`](../frontier/ResidualEdges.lean#L83) | §23 |
| [`Flat.ResidualEdges.Bank.flow`](../frontier/ResidualEdges.lean#L84) | §23 |
| [`Flat.ResidualEdges.Bank.data`](../frontier/ResidualEdges.lean#L86-L87) | §23 |
| [`Flat.ResidualEdges.Bank.put`](../frontier/ResidualEdges.lean#L89-L99) (private) | §23 |
| [`Flat.ResidualEdges.Bank.set`](../frontier/ResidualEdges.lean#L101-L106) (private) · [statement](../frontier/ResidualEdges.lean#L101-L102) · [proof](../frontier/ResidualEdges.lean#L103-L106) | §23 |
| [`Flat.ResidualEdges.Run`](../frontier/ResidualEdges.lean#L108-L109) | §23 |
| [`Flat.ResidualEdges.load`](../frontier/ResidualEdges.lean#L113-L118) (private) · [statement](../frontier/ResidualEdges.lean#L113-L115) · [proof](../frontier/ResidualEdges.lean#L116-L118) | §23 |
| [`Flat.ResidualEdges.inc`](../frontier/ResidualEdges.lean#L120-L125) (private) · [statement](../frontier/ResidualEdges.lean#L120-L122) · [proof](../frontier/ResidualEdges.lean#L123-L125) | §23 |
| [`Flat.ResidualEdges.store`](../frontier/ResidualEdges.lean#L127-L132) (private) · [statement](../frontier/ResidualEdges.lean#L127-L130) · [proof](../frontier/ResidualEdges.lean#L131-L132) | §23 |
| [`Flat.ResidualEdges.fetch`](../frontier/ResidualEdges.lean#L134-L153) (private) · [statement](../frontier/ResidualEdges.lean#L134-L137) · [proof](../frontier/ResidualEdges.lean#L138-L153) | §23 |
| [`Flat.ResidualEdges.pair`](../frontier/ResidualEdges.lean#L155-L161) (private) · [statement](../frontier/ResidualEdges.lean#L155) · [proof](../frontier/ResidualEdges.lean#L156-L161) | §23 |
| [`Flat.ResidualEdges.blank`](../frontier/ResidualEdges.lean#L163-L164) (private) · [statement](../frontier/ResidualEdges.lean#L163) · [proof](../frontier/ResidualEdges.lean#L164) | §23 |
| [`Flat.ResidualEdges.forward`](../frontier/ResidualEdges.lean#L166-L187) (private) · [statement](../frontier/ResidualEdges.lean#L166-L169) · [proof](../frontier/ResidualEdges.lean#L170-L187) | [residualedges L55](residualedges.tex#L55) |
| [`Flat.ResidualEdges.backward`](../frontier/ResidualEdges.lean#L189-L211) (private) · [statement](../frontier/ResidualEdges.lean#L189-L192) · [proof](../frontier/ResidualEdges.lean#L193-L211) | [residualedges L59](residualedges.tex#L59) |
| [`Flat.ResidualEdges.wire`](../frontier/ResidualEdges.lean#L213-L232) (private) · [statement](../frontier/ResidualEdges.lean#L213-L219) · [proof](../frontier/ResidualEdges.lean#L220-L232) | §23 |
| [`Flat.ResidualEdges.packed`](../frontier/ResidualEdges.lean#L234-L238) (private) · [statement](../frontier/ResidualEdges.lean#L234-L235) · [proof](../frontier/ResidualEdges.lean#L236-L238) | §23 |
| [`Flat.ResidualEdges.scan`](../frontier/ResidualEdges.lean#L240-L286) (private) · [statement](../frontier/ResidualEdges.lean#L240-L246) · [proof](../frontier/ResidualEdges.lean#L247-L286) | §23 |
| [`Flat.ResidualEdges.entry`](../frontier/ResidualEdges.lean#L288-L289) | §23 |
| [`Flat.ResidualEdges.cost`](../frontier/ResidualEdges.lean#L291) | §23 |
| [`Flat.ResidualEdges.cost_le`](../frontier/ResidualEdges.lean#L293-L295) · [statement](../frontier/ResidualEdges.lean#L293) · [proof](../frontier/ResidualEdges.lean#L294-L295) | [residualedges L31](residualedges.tex#L31), [residualedges L42](residualedges.tex#L42) |
| [`Flat.ResidualEdges.Built.mk`](../frontier/ResidualEdges.lean#L297) | §23 |
| [`Flat.ResidualEdges.Built`](../frontier/ResidualEdges.lean#L297-L305) | §23 |
| [`Flat.ResidualEdges.Built.casesOn`](../frontier/ResidualEdges.lean#L297-L305) | §23 |
| [`Flat.ResidualEdges.Built.rec`](../frontier/ResidualEdges.lean#L297-L305) | §23 |
| [`Flat.ResidualEdges.Built.recOn`](../frontier/ResidualEdges.lean#L297-L305) | §23 |
| [`Flat.ResidualEdges.Built.words`](../frontier/ResidualEdges.lean#L299) | §23 |
| [`Flat.ResidualEdges.Built.frame`](../frontier/ResidualEdges.lean#L300) | §23 |
| [`Flat.ResidualEdges.Built.edges`](../frontier/ResidualEdges.lean#L301) | §23 |
| [`Flat.ResidualEdges.Built.written`](../frontier/ResidualEdges.lean#L302) | §23 |
| [`Flat.ResidualEdges.Built.start`](../frontier/ResidualEdges.lean#L303) | §23 |
| [`Flat.ResidualEdges.Built.trace`](../frontier/ResidualEdges.lean#L304) | §23 |
| [`Flat.ResidualEdges.Built.halt`](../frontier/ResidualEdges.lean#L307-L311) · [statement](../frontier/ResidualEdges.lean#L307-L309) · [proof](../frontier/ResidualEdges.lean#L310-L311) | [residualedges L31](residualedges.tex#L31), [residualedges L42](residualedges.tex#L42) |
| [`Flat.ResidualEdges.Built.bounded`](../frontier/ResidualEdges.lean#L313-L315) · [statement](../frontier/ResidualEdges.lean#L313-L314) · [proof](../frontier/ResidualEdges.lean#L315) | [residualedges L69](residualedges.tex#L69) |
| [`Flat.ResidualEdges.Built.append`](../frontier/ResidualEdges.lean#L319-L323) · [statement](../frontier/ResidualEdges.lean#L319-L321) · [proof](../frontier/ResidualEdges.lean#L322-L323) | [residual L31](residual.tex#L31), [residualedges L72](residualedges.tex#L72) |
| [`Flat.ResidualEdges.execute`](../frontier/ResidualEdges.lean#L325-L352) · [statement](../frontier/ResidualEdges.lean#L325-L329) · [proof](../frontier/ResidualEdges.lean#L330-L352) | [residualedges L31](residualedges.tex#L31), [residualedges L42](residualedges.tex#L42) |

### [ResidualRows](../frontier/ResidualRows.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.ResidualRows.entry`](../frontier/ResidualRows.lean#L21-L23) | [residualrows L3](residualrows.tex#L3) |
| [`Flat.ResidualRows.cost`](../frontier/ResidualRows.lean#L25) | §23 |
| [`Flat.ResidualRows.cost_le`](../frontier/ResidualRows.lean#L27-L30) · [statement](../frontier/ResidualRows.lean#L27-L28) · [proof](../frontier/ResidualRows.lean#L29-L30) | [residualrows L13](residualrows.tex#L13), [residualrows L24](residualrows.tex#L24) |
| [`Flat.ResidualRows.bounded`](../frontier/ResidualRows.lean#L32-L39) · [statement](../frontier/ResidualRows.lean#L32-L35) · [proof](../frontier/ResidualRows.lean#L36-L39) | [residualrows L13](residualrows.tex#L13), [residualrows L24](residualrows.tex#L24) |
| [`Flat.ResidualRows.tables`](../frontier/ResidualRows.lean#L43-L44) | [residualrows L3](residualrows.tex#L3) |
| [`Flat.ResidualRows.Built.mk`](../frontier/ResidualRows.lean#L46) | §23 |
| [`Flat.ResidualRows.Built`](../frontier/ResidualRows.lean#L46-L56) | §23 |
| [`Flat.ResidualRows.Built.casesOn`](../frontier/ResidualRows.lean#L46-L56) | §23 |
| [`Flat.ResidualRows.Built.rec`](../frontier/ResidualRows.lean#L46-L56) | §23 |
| [`Flat.ResidualRows.Built.recOn`](../frontier/ResidualRows.lean#L46-L56) | §23 |
| [`Flat.ResidualRows.Built.pos`](../frontier/ResidualRows.lean#L48) | §23 |
| [`Flat.ResidualRows.Built.frame`](../frontier/ResidualRows.lean#L49) | §23 |
| [`Flat.ResidualRows.Built.words`](../frontier/ResidualRows.lean#L50) | §23 |
| [`Flat.ResidualRows.Built.forward`](../frontier/ResidualRows.lean#L51) | §23 |
| [`Flat.ResidualRows.Built.reverse`](../frontier/ResidualRows.lean#L52) | §23 |
| [`Flat.ResidualRows.Built.pools`](../frontier/ResidualRows.lean#L53) | §23 |
| [`Flat.ResidualRows.Built.trace`](../frontier/ResidualRows.lean#L54) | §23 |
| [`Flat.ResidualRows.Built.halt`](../frontier/ResidualRows.lean#L56) | §23 |
| [`Flat.ResidualRows.execute`](../frontier/ResidualRows.lean#L58-L93) · [statement](../frontier/ResidualRows.lean#L58-L62) · [proof](../frontier/ResidualRows.lean#L63-L93) | [residualrows L13](residualrows.tex#L13), [residualrows L24](residualrows.tex#L24) |

### [ResidualPass](../frontier/ResidualPass.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.ResidualPass.entry`](../frontier/ResidualPass.lean#L23-L24) | [residualpass L3](residualpass.tex#L3) |
| [`Flat.ResidualPass.cost`](../frontier/ResidualPass.lean#L26-L27) | §23 |
| [`Flat.ResidualPass.Cleared.mk`](../frontier/ResidualPass.lean#L29) | §23 |
| [`Flat.ResidualPass.Cleared`](../frontier/ResidualPass.lean#L29-L36) | §23 |
| [`Flat.ResidualPass.Cleared.casesOn`](../frontier/ResidualPass.lean#L29-L36) | §23 |
| [`Flat.ResidualPass.Cleared.rec`](../frontier/ResidualPass.lean#L29-L36) | §23 |
| [`Flat.ResidualPass.Cleared.recOn`](../frontier/ResidualPass.lean#L29-L36) | §23 |
| [`Flat.ResidualPass.Cleared.words`](../frontier/ResidualPass.lean#L30) | §23 |
| [`Flat.ResidualPass.Cleared.frame`](../frontier/ResidualPass.lean#L31) | §23 |
| [`Flat.ResidualPass.Cleared.zero`](../frontier/ResidualPass.lean#L32) | §23 |
| [`Flat.ResidualPass.Cleared.initial`](../frontier/ResidualPass.lean#L33) | §23 |
| [`Flat.ResidualPass.Cleared.trace`](../frontier/ResidualPass.lean#L34) | §23 |
| [`Flat.ResidualPass.Cleared.halt`](../frontier/ResidualPass.lean#L36) | §23 |
| [`Flat.ResidualPass.reset`](../frontier/ResidualPass.lean#L38-L53) · [statement](../frontier/ResidualPass.lean#L38-L40) · [proof](../frontier/ResidualPass.lean#L41-L53) | [residualpass L12](residualpass.tex#L12), [residualpass L24](residualpass.tex#L24) |
| [`Flat.ResidualPass.diagonal`](../frontier/ResidualPass.lean#L55-L61) (private) · [statement](../frontier/ResidualPass.lean#L55-L58) · [proof](../frontier/ResidualPass.lean#L59-L61) | §23 |
| [`Flat.ResidualPass.roots`](../frontier/ResidualPass.lean#L65-L66) | [residualpass L3](residualpass.tex#L3) |
| [`Flat.ResidualPass.Done.mk`](../frontier/ResidualPass.lean#L68) | §23 |
| [`Flat.ResidualPass.Done`](../frontier/ResidualPass.lean#L68-L81) | [residualpass L3](residualpass.tex#L3) |
| [`Flat.ResidualPass.Done.casesOn`](../frontier/ResidualPass.lean#L68-L81) | §23 |
| [`Flat.ResidualPass.Done.rec`](../frontier/ResidualPass.lean#L68-L81) | §23 |
| [`Flat.ResidualPass.Done.recOn`](../frontier/ResidualPass.lean#L68-L81) | §23 |
| [`Flat.ResidualPass.Done.words`](../frontier/ResidualPass.lean#L70) | §23 |
| [`Flat.ResidualPass.Done.frame`](../frontier/ResidualPass.lean#L71) | §23 |
| [`Flat.ResidualPass.Done.ranks`](../frontier/ResidualPass.lean#L72) | §23 |
| [`Flat.ResidualPass.Done.trace`](../frontier/ResidualPass.lean#L73) | §23 |
| [`Flat.ResidualPass.execute`](../frontier/ResidualPass.lean#L85-L129) · [statement](../frontier/ResidualPass.lean#L85-L91) · [proof](../frontier/ResidualPass.lean#L92-L129) | [residualpass L12](residualpass.tex#L12), [residualpass L24](residualpass.tex#L24) |
| [`Flat.ResidualPass.Done.measured`](../frontier/ResidualPass.lean#L134-L172) · [statement](../frontier/ResidualPass.lean#L134-L151) · [proof](../frontier/ResidualPass.lean#L152-L172) | [residualpass L52](residualpass.tex#L52), [residualpass L59](residualpass.tex#L59) |
| [`Flat.ResidualPass.cost_eq`](../frontier/ResidualPass.lean#L175-L178) · [statement](../frontier/ResidualPass.lean#L175-L176) · [proof](../frontier/ResidualPass.lean#L177-L178) | [residualpass L52](residualpass.tex#L52), [residualpass L59](residualpass.tex#L59) |
| [`Flat.ResidualPass.cost_le`](../frontier/ResidualPass.lean#L181-L184) · [statement](../frontier/ResidualPass.lean#L181-L182) · [proof](../frontier/ResidualPass.lean#L183-L184) | [residualpass L52](residualpass.tex#L52), [residualpass L59](residualpass.tex#L59) |

### [Residual](../frontier/Residual.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Residual.cost`](../frontier/Residual.lean#L17-L19) | [residual L3](residual.tex#L3) |
| [`Flat.Residual.cost_eq`](../frontier/Residual.lean#L21-L25) · [statement](../frontier/Residual.lean#L21-L22) · [proof](../frontier/Residual.lean#L23-L25) | [netmedian L52](netmedian.tex#L52), [residual L13](residual.tex#L13), [residual L23](residual.tex#L23) |
| [`Flat.Residual.Computed.mk`](../frontier/Residual.lean#L29) | §23 |
| [`Flat.Residual.Computed`](../frontier/Residual.lean#L29-L39) | [residual L3](residual.tex#L3) |
| [`Flat.Residual.Computed.casesOn`](../frontier/Residual.lean#L29-L39) | §23 |
| [`Flat.Residual.Computed.rec`](../frontier/Residual.lean#L29-L39) | §23 |
| [`Flat.Residual.Computed.recOn`](../frontier/Residual.lean#L29-L39) | §23 |
| [`Flat.Residual.Computed.words`](../frontier/Residual.lean#L31) | §23 |
| [`Flat.Residual.Computed.frame`](../frontier/Residual.lean#L32) | §23 |
| [`Flat.Residual.Computed.ranks`](../frontier/Residual.lean#L33) | §23 |
| [`Flat.Residual.Computed.size`](../frontier/Residual.lean#L34) | §23 |
| [`Flat.Residual.Computed.trace`](../frontier/Residual.lean#L35) | §23 |
| [`Flat.Residual.execute`](../frontier/Residual.lean#L43-L76) · [statement](../frontier/Residual.lean#L43-L50) · [proof](../frontier/Residual.lean#L51-L76) | [netmedian L26](netmedian.tex#L26), [residual L13](residual.tex#L13), [residual L23](residual.tex#L23) |

### [MedianRead](../frontier/MedianRead.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.MedianRead.program`](../frontier/MedianRead.lean#L23-L31) | §23 |
| [`Flat.MedianRead.fixed`](../frontier/MedianRead.lean#L33-L36) · [statement](../frontier/MedianRead.lean#L33) · [proof](../frontier/MedianRead.lean#L34-L36) | [medianread L28](medianread.tex#L28) |
| [`Flat.MedianRead.Bank.mk`](../frontier/MedianRead.lean#L38) | §23 |
| [`Flat.MedianRead.Bank.mk.noConfusion`](../frontier/MedianRead.lean#L38) | §23 |
| [`Flat.MedianRead.Bank`](../frontier/MedianRead.lean#L38-L50) | §23 |
| [`Flat.MedianRead.Bank.casesOn`](../frontier/MedianRead.lean#L38-L50) | §23 |
| [`Flat.MedianRead.Bank.noConfusion`](../frontier/MedianRead.lean#L38-L50) | §23 |
| [`Flat.MedianRead.Bank.rec`](../frontier/MedianRead.lean#L38-L50) | §23 |
| [`Flat.MedianRead.Bank.recOn`](../frontier/MedianRead.lean#L38-L50) | §23 |
| [`Flat.MedianRead.Bank.mem`](../frontier/MedianRead.lean#L39) | §23 |
| [`Flat.MedianRead.Bank.i`](../frontier/MedianRead.lean#L40) | §23 |
| [`Flat.MedianRead.Bank.e`](../frontier/MedianRead.lean#L41) | §23 |
| [`Flat.MedianRead.Bank.g`](../frontier/MedianRead.lean#L42) | §23 |
| [`Flat.MedianRead.Bank.c`](../frontier/MedianRead.lean#L43) | §23 |
| [`Flat.MedianRead.Bank.sb`](../frontier/MedianRead.lean#L44) | §23 |
| [`Flat.MedianRead.Bank.tb`](../frontier/MedianRead.lean#L45) | §23 |
| [`Flat.MedianRead.Bank.rb`](../frontier/MedianRead.lean#L46) | §23 |
| [`Flat.MedianRead.Bank.j`](../frontier/MedianRead.lean#L47) | §23 |
| [`Flat.MedianRead.Bank.x`](../frontier/MedianRead.lean#L48) | §23 |
| [`Flat.MedianRead.Bank.y`](../frontier/MedianRead.lean#L49) | §23 |
| [`Flat.MedianRead.Bank.z`](../frontier/MedianRead.lean#L50) | §23 |
| [`Flat.MedianRead.Bank.data`](../frontier/MedianRead.lean#L52-L53) | §23 |
| [`Flat.MedianRead.entry`](../frontier/MedianRead.lean#L55-L56) | [medianread L3](medianread.tex#L3) |
| [`Flat.MedianRead.Run`](../frontier/MedianRead.lean#L58-L59) | §23 |
| [`Flat.MedianRead.Bank.put`](../frontier/MedianRead.lean#L61-L68) (private) | §23 |
| [`Flat.MedianRead.Bank.set`](../frontier/MedianRead.lean#L70-L75) (private) · [statement](../frontier/MedianRead.lean#L70-L71) · [proof](../frontier/MedianRead.lean#L72-L75) | §23 |
| [`Flat.MedianRead.add`](../frontier/MedianRead.lean#L79-L85) (private) · [statement](../frontier/MedianRead.lean#L79-L82) · [proof](../frontier/MedianRead.lean#L83-L85) | §23 |
| [`Flat.MedianRead.load`](../frontier/MedianRead.lean#L87-L93) (private) · [statement](../frontier/MedianRead.lean#L87-L90) · [proof](../frontier/MedianRead.lean#L91-L93) | §23 |
| [`Flat.MedianRead.fetch`](../frontier/MedianRead.lean#L95-L111) (private) · [statement](../frontier/MedianRead.lean#L95-L98) · [proof](../frontier/MedianRead.lean#L99-L111) | [medianread L33](medianread.tex#L33) |
| [`Flat.MedianRead.pick`](../frontier/MedianRead.lean#L113-L139) (private) · [statement](../frontier/MedianRead.lean#L113-L114) · [proof](../frontier/MedianRead.lean#L115-L139) | §23 |
| [`Flat.MedianRead.store`](../frontier/MedianRead.lean#L141-L163) (private) · [statement](../frontier/MedianRead.lean#L141-L142) · [proof](../frontier/MedianRead.lean#L143-L163) | §23 |
| [`Flat.MedianRead.advance`](../frontier/MedianRead.lean#L165-L168) (private) · [statement](../frontier/MedianRead.lean#L165-L166) · [proof](../frontier/MedianRead.lean#L167-L168) | §23 |
| [`Flat.MedianRead.event`](../frontier/MedianRead.lean#L170-L171) | [medianread L3](medianread.tex#L3) |
| [`Flat.MedianRead.iteration`](../frontier/MedianRead.lean#L173-L186) (private) · [statement](../frontier/MedianRead.lean#L173-L177) · [proof](../frontier/MedianRead.lean#L178-L186) | [medianread L41](medianread.tex#L41) |
| [`Flat.MedianRead.scan`](../frontier/MedianRead.lean#L188-L230) (private) · [statement](../frontier/MedianRead.lean#L188-L195) · [proof](../frontier/MedianRead.lean#L196-L230) | [medianread L48](medianread.tex#L48) |
| [`Flat.MedianRead.cost`](../frontier/MedianRead.lean#L232) | §23 |
| [`Flat.MedianRead.cost_le`](../frontier/MedianRead.lean#L234-L236) · [statement](../frontier/MedianRead.lean#L234) · [proof](../frontier/MedianRead.lean#L235-L236) | [medianread L14](medianread.tex#L14), [medianread L26](medianread.tex#L26) |
| [`Flat.MedianRead.Stored.mk`](../frontier/MedianRead.lean#L238) | §23 |
| [`Flat.MedianRead.Stored`](../frontier/MedianRead.lean#L238-L246) | §23 |
| [`Flat.MedianRead.Stored.casesOn`](../frontier/MedianRead.lean#L238-L246) | §23 |
| [`Flat.MedianRead.Stored.rec`](../frontier/MedianRead.lean#L238-L246) | §23 |
| [`Flat.MedianRead.Stored.recOn`](../frontier/MedianRead.lean#L238-L246) | §23 |
| [`Flat.MedianRead.Stored.words`](../frontier/MedianRead.lean#L240) | §23 |
| [`Flat.MedianRead.Stored.frame`](../frontier/MedianRead.lean#L241) | §23 |
| [`Flat.MedianRead.Stored.read`](../frontier/MedianRead.lean#L242) | §23 |
| [`Flat.MedianRead.Stored.bound`](../frontier/MedianRead.lean#L243) | §23 |
| [`Flat.MedianRead.Stored.initial`](../frontier/MedianRead.lean#L244) | §23 |
| [`Flat.MedianRead.Stored.trace`](../frontier/MedianRead.lean#L245) | §23 |
| [`Flat.MedianRead.Stored.halt`](../frontier/MedianRead.lean#L246) | §23 |
| [`Flat.MedianRead.Stored.bounded`](../frontier/MedianRead.lean#L248-L251) · [statement](../frontier/MedianRead.lean#L248-L250) · [proof](../frontier/MedianRead.lean#L251) | [medianread L14](medianread.tex#L14), [medianread L26](medianread.tex#L26) |
| [`Flat.MedianRead.execute`](../frontier/MedianRead.lean#L253-L290) · [statement](../frontier/MedianRead.lean#L253-L261) · [proof](../frontier/MedianRead.lean#L262-L290) | [medianread L14](medianread.tex#L14), [medianread L26](medianread.tex#L26), [netmedian L38](netmedian.tex#L38) |

### [MedianFill](../frontier/MedianFill.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.MedianFill.program`](../frontier/MedianFill.lean#L21-L30) | [medianfill L3](medianfill.tex#L3) |
| [`Flat.MedianFill.fixed`](../frontier/MedianFill.lean#L32-L35) · [statement](../frontier/MedianFill.lean#L32) · [proof](../frontier/MedianFill.lean#L33-L35) | [medianfill L27](medianfill.tex#L27) |
| [`Flat.MedianFill.Bank.mk`](../frontier/MedianFill.lean#L37) | §23 |
| [`Flat.MedianFill.Bank.mk.noConfusion`](../frontier/MedianFill.lean#L37) | §23 |
| [`Flat.MedianFill.Bank`](../frontier/MedianFill.lean#L37-L46) | §23 |
| [`Flat.MedianFill.Bank.casesOn`](../frontier/MedianFill.lean#L37-L46) | §23 |
| [`Flat.MedianFill.Bank.noConfusion`](../frontier/MedianFill.lean#L37-L46) | §23 |
| [`Flat.MedianFill.Bank.rec`](../frontier/MedianFill.lean#L37-L46) | §23 |
| [`Flat.MedianFill.Bank.recOn`](../frontier/MedianFill.lean#L37-L46) | §23 |
| [`Flat.MedianFill.Bank.mem`](../frontier/MedianFill.lean#L38) | §23 |
| [`Flat.MedianFill.Bank.i`](../frontier/MedianFill.lean#L39) | §23 |
| [`Flat.MedianFill.Bank.e`](../frontier/MedianFill.lean#L40) | §23 |
| [`Flat.MedianFill.Bank.g`](../frontier/MedianFill.lean#L41) | §23 |
| [`Flat.MedianFill.Bank.b`](../frontier/MedianFill.lean#L42) | §23 |
| [`Flat.MedianFill.Bank.n`](../frontier/MedianFill.lean#L43) | §23 |
| [`Flat.MedianFill.Bank.x`](../frontier/MedianFill.lean#L44) | §23 |
| [`Flat.MedianFill.Bank.y`](../frontier/MedianFill.lean#L45) | §23 |
| [`Flat.MedianFill.Bank.z`](../frontier/MedianFill.lean#L46) | §23 |
| [`Flat.MedianFill.Bank.data`](../frontier/MedianFill.lean#L48-L49) | §23 |
| [`Flat.MedianFill.Bank.put`](../frontier/MedianFill.lean#L51-L57) (private) | §23 |
| [`Flat.MedianFill.Bank.set`](../frontier/MedianFill.lean#L59-L64) (private) · [statement](../frontier/MedianFill.lean#L59-L60) · [proof](../frontier/MedianFill.lean#L61-L64) | §23 |
| [`Flat.MedianFill.Run`](../frontier/MedianFill.lean#L66-L67) | §23 |
| [`Flat.MedianFill.load`](../frontier/MedianFill.lean#L71-L76) (private) · [statement](../frontier/MedianFill.lean#L71-L73) · [proof](../frontier/MedianFill.lean#L74-L76) | §23 |
| [`Flat.MedianFill.alu`](../frontier/MedianFill.lean#L78-L82) (private) · [statement](../frontier/MedianFill.lean#L78-L80) · [proof](../frontier/MedianFill.lean#L81-L82) | §23 |
| [`Flat.MedianFill.choose`](../frontier/MedianFill.lean#L84-L99) (private) · [statement](../frontier/MedianFill.lean#L84-L85) · [proof](../frontier/MedianFill.lean#L86-L99) | §23 |
| [`Flat.MedianFill.fetch`](../frontier/MedianFill.lean#L101-L119) (private) · [statement](../frontier/MedianFill.lean#L101-L104) · [proof](../frontier/MedianFill.lean#L105-L119) | [medianfill L34](medianfill.tex#L34) |
| [`Flat.MedianFill.skip`](../frontier/MedianFill.lean#L121-L124) (private) · [statement](../frontier/MedianFill.lean#L121) · [proof](../frontier/MedianFill.lean#L122-L124) | [medianfill L40](medianfill.tex#L40) |
| [`Flat.MedianFill.increment`](../frontier/MedianFill.lean#L126-L141) (private) · [statement](../frontier/MedianFill.lean#L126-L128) · [proof](../frontier/MedianFill.lean#L129-L141) | [medianfill L40](medianfill.tex#L40) |
| [`Flat.MedianFill.bins`](../frontier/MedianFill.lean#L145-L146) (private) | §23 |
| [`Flat.MedianFill.scan`](../frontier/MedianFill.lean#L148-L197) (private) · [statement](../frontier/MedianFill.lean#L148-L154) · [proof](../frontier/MedianFill.lean#L155-L197) | §23 |
| [`Flat.MedianFill.packed`](../frontier/MedianFill.lean#L199-L203) (private) · [statement](../frontier/MedianFill.lean#L199-L200) · [proof](../frontier/MedianFill.lean#L201-L203) | §23 |
| [`Flat.MedianFill.agreement`](../frontier/MedianFill.lean#L205-L212) · [statement](../frontier/MedianFill.lean#L205-L207) · [proof](../frontier/MedianFill.lean#L208-L212) | §23 |
| [`Flat.MedianFill.entry`](../frontier/MedianFill.lean#L214-L215) | [medianfill L3](medianfill.tex#L3) |
| [`Flat.MedianFill.cost`](../frontier/MedianFill.lean#L218) | §23 |
| [`Flat.MedianFill.cost_le`](../frontier/MedianFill.lean#L220-L222) · [statement](../frontier/MedianFill.lean#L220) · [proof](../frontier/MedianFill.lean#L221-L222) | [medianfill L13](medianfill.tex#L13), [medianfill L25](medianfill.tex#L25) |
| [`Flat.MedianFill.Filled.mk`](../frontier/MedianFill.lean#L224) | §23 |
| [`Flat.MedianFill.Filled`](../frontier/MedianFill.lean#L224-L233) | §23 |
| [`Flat.MedianFill.Filled.casesOn`](../frontier/MedianFill.lean#L224-L233) | §23 |
| [`Flat.MedianFill.Filled.rec`](../frontier/MedianFill.lean#L224-L233) | §23 |
| [`Flat.MedianFill.Filled.recOn`](../frontier/MedianFill.lean#L224-L233) | §23 |
| [`Flat.MedianFill.Filled.input`](../frontier/MedianFill.lean#L226) | §23 |
| [`Flat.MedianFill.Filled.words`](../frontier/MedianFill.lean#L228) | §23 |
| [`Flat.MedianFill.Filled.frame`](../frontier/MedianFill.lean#L229) | §23 |
| [`Flat.MedianFill.Filled.bins`](../frontier/MedianFill.lean#L230) | §23 |
| [`Flat.MedianFill.Filled.start`](../frontier/MedianFill.lean#L231) | §23 |
| [`Flat.MedianFill.Filled.trace`](../frontier/MedianFill.lean#L232) | §23 |
| [`Flat.MedianFill.Filled.halt`](../frontier/MedianFill.lean#L235-L238) · [statement](../frontier/MedianFill.lean#L235-L236) · [proof](../frontier/MedianFill.lean#L237-L238) | [medianfill L13](medianfill.tex#L13), [medianfill L25](medianfill.tex#L25) |
| [`Flat.MedianFill.Filled.count`](../frontier/MedianFill.lean#L240-L242) · [statement](../frontier/MedianFill.lean#L240-L241) · [proof](../frontier/MedianFill.lean#L242) | [medianfill L61](medianfill.tex#L61) |
| [`Flat.MedianFill.Filled.bounded`](../frontier/MedianFill.lean#L244-L246) · [statement](../frontier/MedianFill.lean#L244-L245) · [proof](../frontier/MedianFill.lean#L246) | [medianfill L54](medianfill.tex#L54) |
| [`Flat.MedianFill.execute`](../frontier/MedianFill.lean#L248-L276) · [statement](../frontier/MedianFill.lean#L248-L252) · [proof](../frontier/MedianFill.lean#L253-L276) | [medianfill L13](medianfill.tex#L13), [medianfill L25](medianfill.tex#L25) |

### [MedianScan](../frontier/MedianScan.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.MedianScan.cross`](../frontier/MedianScan.lean#L19-L20) | [medianscan L3](medianscan.tex#L3) |
| [`Flat.MedianScan.encode`](../frontier/MedianScan.lean#L22) | [medianscan L3](medianscan.tex#L3) |
| [`Flat.MedianScan.cross_lt`](../frontier/MedianScan.lean#L24-L25) · [statement](../frontier/MedianScan.lean#L24) · [proof](../frontier/MedianScan.lean#L25) | §23 |
| [`Flat.MedianScan.bound`](../frontier/MedianScan.lean#L27-L30) · [statement](../frontier/MedianScan.lean#L27) · [proof](../frontier/MedianScan.lean#L28-L30) | §23 |
| [`Flat.MedianScan.crossing`](../frontier/MedianScan.lean#L32-L40) · [statement](../frontier/MedianScan.lean#L32-L37) · [proof](../frontier/MedianScan.lean#L38-L40) | [medianscan L15](medianscan.tex#L15), [medianscan L25](medianscan.tex#L25) |
| [`Flat.MedianScan.program`](../frontier/MedianScan.lean#L45-L49) | §23 |
| [`Flat.MedianScan.fixed`](../frontier/MedianScan.lean#L51-L54) · [statement](../frontier/MedianScan.lean#L51) · [proof](../frontier/MedianScan.lean#L52-L54) | §23 |
| [`Flat.MedianScan.regs`](../frontier/MedianScan.lean#L56) | §23 |
| [`Flat.MedianScan.entry`](../frontier/MedianScan.lean#L58-L59) | §23 |
| [`Flat.MedianScan.cost`](../frontier/MedianScan.lean#L61-L64) | §23 |
| [`Flat.MedianScan.cost_sharp`](../frontier/MedianScan.lean#L66-L71) · [statement](../frontier/MedianScan.lean#L66-L67) · [proof](../frontier/MedianScan.lean#L68-L71) | [medianscan L15](medianscan.tex#L15), [medianscan L25](medianscan.tex#L25) |
| [`Flat.MedianScan.cost_le`](../frontier/MedianScan.lean#L73-L76) · [statement](../frontier/MedianScan.lean#L73-L74) · [proof](../frontier/MedianScan.lean#L75-L76) | §23 |
| [`Flat.MedianScan.add`](../frontier/MedianScan.lean#L78-L83) (private) · [statement](../frontier/MedianScan.lean#L78-L81) · [proof](../frontier/MedianScan.lean#L82-L83) | §23 |
| [`Flat.MedianScan.read`](../frontier/MedianScan.lean#L86-L110) (private) · [statement](../frontier/MedianScan.lean#L86-L88) · [proof](../frontier/MedianScan.lean#L89-L110) | §23 |
| [`Flat.MedianScan.stop`](../frontier/MedianScan.lean#L112-L116) (private) · [statement](../frontier/MedianScan.lean#L112-L113) · [proof](../frontier/MedianScan.lean#L114-L116) | §23 |
| [`Flat.MedianScan.more`](../frontier/MedianScan.lean#L118-L135) (private) · [statement](../frontier/MedianScan.lean#L118-L120) · [proof](../frontier/MedianScan.lean#L121-L135) | §23 |
| [`Flat.MedianScan.partialScan`](../frontier/MedianScan.lean#L138-L139) | §23 |
| [`Flat.MedianScan.Progress`](../frontier/MedianScan.lean#L143-L148) | §23 |
| [`Flat.MedianScan.progress`](../frontier/MedianScan.lean#L150-L182) · [statement](../frontier/MedianScan.lean#L150-L152) · [proof](../frontier/MedianScan.lean#L153-L182) | [medianscan L32](medianscan.tex#L32) |
| [`Flat.MedianScan.bounded`](../frontier/MedianScan.lean#L184-L191) · [statement](../frontier/MedianScan.lean#L184-L186) · [proof](../frontier/MedianScan.lean#L187-L191) | §23 |
| [`Flat.MedianScan.Scanned.mk`](../frontier/MedianScan.lean#L193) | §23 |
| [`Flat.MedianScan.Scanned`](../frontier/MedianScan.lean#L193-L200) | §23 |
| [`Flat.MedianScan.Scanned.casesOn`](../frontier/MedianScan.lean#L193-L200) | §23 |
| [`Flat.MedianScan.Scanned.rec`](../frontier/MedianScan.lean#L193-L200) | §23 |
| [`Flat.MedianScan.Scanned.recOn`](../frontier/MedianScan.lean#L193-L200) | §23 |
| [`Flat.MedianScan.Scanned.start`](../frontier/MedianScan.lean#L194) | §23 |
| [`Flat.MedianScan.Scanned.trace`](../frontier/MedianScan.lean#L195) | §23 |
| [`Flat.MedianScan.Scanned.halt`](../frontier/MedianScan.lean#L197) | §23 |
| [`Flat.MedianScan.Scanned.bound`](../frontier/MedianScan.lean#L199) | §23 |
| [`Flat.MedianScan.Scanned.le`](../frontier/MedianScan.lean#L200) | §23 |
| [`Flat.MedianScan.execute`](../frontier/MedianScan.lean#L202-L228) · [statement](../frontier/MedianScan.lean#L202-L204) · [proof](../frontier/MedianScan.lean#L205-L228) | [medianscan L15](medianscan.tex#L15), [medianscan L25](medianscan.tex#L25) |
| [`Flat.MedianScan.Scanned.run_bound`](../frontier/MedianScan.lean#L230-L233) · [statement](../frontier/MedianScan.lean#L230-L232) · [proof](../frontier/MedianScan.lean#L233) | §23 |
| [`Flat.MedianScan.decode`](../frontier/MedianScan.lean#L237) | §23 |
| [`Flat.MedianScan.decode_cross`](../frontier/MedianScan.lean#L239-L243) · [statement](../frontier/MedianScan.lean#L239-L240) · [proof](../frontier/MedianScan.lean#L241-L243) | [medianscan L54](medianscan.tex#L54) |
| [`Flat.MedianScan.pair_eq`](../frontier/MedianScan.lean#L247-L255) · [statement](../frontier/MedianScan.lean#L247-L252) · [proof](../frontier/MedianScan.lean#L253-L255) | [medianscan L54](medianscan.tex#L54), [netmedian L47](netmedian.tex#L47) |

### [MedianPair](../frontier/MedianPair.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.MedianPair.pair_eq`](../frontier/MedianPair.lean#L21-L25) · [statement](../frontier/MedianPair.lean#L21-L23) · [proof](../frontier/MedianPair.lean#L24-L25) | [medianpair L10](medianpair.tex#L10), [medianpair L15](medianpair.tex#L15) |
| [`Flat.MedianPair.program`](../frontier/MedianPair.lean#L30-L35) | [medianpair L24](medianpair.tex#L24) |
| [`Flat.MedianPair.fixed`](../frontier/MedianPair.lean#L37-L40) · [statement](../frontier/MedianPair.lean#L37) · [proof](../frontier/MedianPair.lean#L38-L40) | [medianpair L43](medianpair.tex#L43) |
| [`Flat.MedianPair.regs`](../frontier/MedianPair.lean#L42-L43) | §23 |
| [`Flat.MedianPair.entry`](../frontier/MedianPair.lean#L45-L46) | [medianpair L3](medianpair.tex#L3) |
| [`Flat.MedianPair.cost`](../frontier/MedianPair.lean#L48) | §23 |
| [`Flat.MedianPair.cost_le`](../frontier/MedianPair.lean#L50-L52) · [statement](../frontier/MedianPair.lean#L50) · [proof](../frontier/MedianPair.lean#L51-L52) | [medianpair L32](medianpair.tex#L32), [medianpair L41](medianpair.tex#L41) |
| [`Flat.MedianPair.fetch`](../frontier/MedianPair.lean#L54-L86) (private) · [statement](../frontier/MedianPair.lean#L54-L56) · [proof](../frontier/MedianPair.lean#L57-L86) | [medianpair L47](medianpair.tex#L47) |
| [`Flat.MedianPair.strict`](../frontier/MedianPair.lean#L88-L108) (private) · [statement](../frontier/MedianPair.lean#L88-L90) · [proof](../frontier/MedianPair.lean#L91-L108) | [medianpair L51](medianpair.tex#L51) |
| [`Flat.MedianPair.weak`](../frontier/MedianPair.lean#L110-L130) (private) · [statement](../frontier/MedianPair.lean#L110-L112) · [proof](../frontier/MedianPair.lean#L113-L130) | [medianpair L51](medianpair.tex#L51) |
| [`Flat.MedianPair.advance`](../frontier/MedianPair.lean#L132-L142) (private) · [statement](../frontier/MedianPair.lean#L132-L134) · [proof](../frontier/MedianPair.lean#L135-L142) | §23 |
| [`Flat.MedianPair.put`](../frontier/MedianPair.lean#L144-L146) (private) | §23 |
| [`Flat.MedianPair.away`](../frontier/MedianPair.lean#L148-L149) (private) · [statement](../frontier/MedianPair.lean#L148) · [proof](../frontier/MedianPair.lean#L149) | §23 |
| [`Flat.MedianPair.iteration`](../frontier/MedianPair.lean#L151-L155) (private) · [statement](../frontier/MedianPair.lean#L151-L154) · [proof](../frontier/MedianPair.lean#L155) | §23 |
| [`Flat.MedianPair.scan`](../frontier/MedianPair.lean#L159-L208) (private) · [statement](../frontier/MedianPair.lean#L159-L167) · [proof](../frontier/MedianPair.lean#L168-L208) | [medianpair L59](medianpair.tex#L59) |
| [`Flat.MedianPair.Written.mk`](../frontier/MedianPair.lean#L212) | §23 |
| [`Flat.MedianPair.Written`](../frontier/MedianPair.lean#L212-L228) | [medianpair L24](medianpair.tex#L24) |
| [`Flat.MedianPair.Written.casesOn`](../frontier/MedianPair.lean#L212-L228) | §23 |
| [`Flat.MedianPair.Written.rec`](../frontier/MedianPair.lean#L212-L228) | §23 |
| [`Flat.MedianPair.Written.recOn`](../frontier/MedianPair.lean#L212-L228) | §23 |
| [`Flat.MedianPair.Written.words`](../frontier/MedianPair.lean#L214) | §23 |
| [`Flat.MedianPair.Written.frame`](../frontier/MedianPair.lean#L215) | §23 |
| [`Flat.MedianPair.Written.left`](../frontier/MedianPair.lean#L216) | §23 |
| [`Flat.MedianPair.Written.right`](../frontier/MedianPair.lean#L217) | §23 |
| [`Flat.MedianPair.Written.times`](../frontier/MedianPair.lean#L218) | §23 |
| [`Flat.MedianPair.Written.graph`](../frontier/MedianPair.lean#L219) | §23 |
| [`Flat.MedianPair.Written.untouched`](../frontier/MedianPair.lean#L220) | §23 |
| [`Flat.MedianPair.Written.initial`](../frontier/MedianPair.lean#L221) | §23 |
| [`Flat.MedianPair.Written.trace`](../frontier/MedianPair.lean#L222) | §23 |
| [`Flat.MedianPair.Written.halt`](../frontier/MedianPair.lean#L227) | §23 |
| [`Flat.MedianPair.Written.le`](../frontier/MedianPair.lean#L228) | §23 |
| [`Flat.MedianPair.bounded`](../frontier/MedianPair.lean#L230-L237) · [statement](../frontier/MedianPair.lean#L230-L232) · [proof](../frontier/MedianPair.lean#L233-L237) | [medianpair L32](medianpair.tex#L32), [medianpair L41](medianpair.tex#L41) |
| [`Flat.MedianPair.execute`](../frontier/MedianPair.lean#L239-L262) · [statement](../frontier/MedianPair.lean#L239-L243) · [proof](../frontier/MedianPair.lean#L244-L262) | [medianpair L32](medianpair.tex#L32), [medianpair L41](medianpair.tex#L41) |

### [NetMedian](../frontier/NetMedian.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.NetMedian.count`](../frontier/NetMedian.lean#L24) | §23 |
| [`Flat.NetMedian.charge`](../frontier/NetMedian.lean#L28-L30) | §23 |
| [`Flat.NetMedian.charge_eq`](../frontier/NetMedian.lean#L32-L36) · [statement](../frontier/NetMedian.lean#L32-L33) · [proof](../frontier/NetMedian.lean#L34-L36) | [netmedian L13](netmedian.tex#L13), [netmedian L25](netmedian.tex#L25) |
| [`Flat.NetMedian.charge_sharp`](../frontier/NetMedian.lean#L41-L47) · [statement](../frontier/NetMedian.lean#L41-L43) · [proof](../frontier/NetMedian.lean#L44-L47) | [netmedian L13](netmedian.tex#L13), [netmedian L25](netmedian.tex#L25), [rootquery L68](rootquery.tex#L68) |
| [`Flat.NetMedian.charge_le`](../frontier/NetMedian.lean#L49-L52) · [statement](../frontier/NetMedian.lean#L49-L51) · [proof](../frontier/NetMedian.lean#L52) | §23 |
| [`Flat.NetMedian.Computed.mk`](../frontier/NetMedian.lean#L54) | §23 |
| [`Flat.NetMedian.Computed`](../frontier/NetMedian.lean#L54-L74) | [netmedian L3](netmedian.tex#L3) |
| [`Flat.NetMedian.Computed.casesOn`](../frontier/NetMedian.lean#L54-L74) | §23 |
| [`Flat.NetMedian.Computed.rec`](../frontier/NetMedian.lean#L54-L74) | §23 |
| [`Flat.NetMedian.Computed.recOn`](../frontier/NetMedian.lean#L54-L74) | §23 |
| [`Flat.NetMedian.Computed.words`](../frontier/NetMedian.lean#L56) | §23 |
| [`Flat.NetMedian.Computed.graph`](../frontier/NetMedian.lean#L57) | §23 |
| [`Flat.NetMedian.Computed.keep`](../frontier/NetMedian.lean#L58) | §23 |
| [`Flat.NetMedian.Computed.left`](../frontier/NetMedian.lean#L59) | §23 |
| [`Flat.NetMedian.Computed.right`](../frontier/NetMedian.lean#L60) | §23 |
| [`Flat.NetMedian.Computed.trace`](../frontier/NetMedian.lean#L61) | §23 |
| [`Flat.NetMedian.execute`](../frontier/NetMedian.lean#L76-L151) · [statement](../frontier/NetMedian.lean#L76-L85) · [proof](../frontier/NetMedian.lean#L86-L151) | [netmedian L13](netmedian.tex#L13), [netmedian L25](netmedian.tex#L25), [rootquery L37](rootquery.tex#L37) |

### [RootQuery](../frontier/RootQuery.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.RootQuery.output`](../frontier/RootQuery.lean#L22-L23) | §23 |
| [`Flat.RootQuery.output_eq`](../frontier/RootQuery.lean#L25-L35) · [statement](../frontier/RootQuery.lean#L25-L26) · [proof](../frontier/RootQuery.lean#L27-L35) | [queryrounds L25](queryrounds.tex#L25), [rootquery L39](rootquery.tex#L39) |
| [`Flat.RootQuery.network`](../frontier/RootQuery.lean#L39-L40) | [rootquery L3](rootquery.tex#L3) |
| [`Flat.RootQuery.flow`](../frontier/RootQuery.lean#L42-L43) | [rootquery L3](rootquery.tex#L3) |
| [`Flat.RootQuery.labels`](../frontier/RootQuery.lean#L45-L46) | [rootquery L3](rootquery.tex#L3) |
| [`Flat.RootQuery.median`](../frontier/RootQuery.lean#L48-L49) | §23 |
| [`Flat.RootQuery.value`](../frontier/RootQuery.lean#L51-L55) · [statement](../frontier/RootQuery.lean#L51-L53) · [proof](../frontier/RootQuery.lean#L54-L55) | [rootquery L28](rootquery.tex#L28) |
| [`Flat.RootQuery.amount`](../frontier/RootQuery.lean#L60-L64) | §23 |
| [`Flat.RootQuery.time_eq`](../frontier/RootQuery.lean#L66-L72) · [statement](../frontier/RootQuery.lean#L66-L68) · [proof](../frontier/RootQuery.lean#L69-L72) | [rootquery L46](rootquery.tex#L46), [rootquery L51](rootquery.tex#L51) |
| [`Flat.RootQuery.charge`](../frontier/RootQuery.lean#L74-L76) | §23 |
| [`Flat.RootQuery.charge_le`](../frontier/RootQuery.lean#L78-L91) · [statement](../frontier/RootQuery.lean#L78-L79) · [proof](../frontier/RootQuery.lean#L80-L91) | [rootquery L46](rootquery.tex#L46), [rootquery L51](rootquery.tex#L51) |
| [`Flat.RootQuery.Trace.mk`](../frontier/RootQuery.lean#L93) | §23 |
| [`Flat.RootQuery.Trace`](../frontier/RootQuery.lean#L93-L99) | §23 |
| [`Flat.RootQuery.Trace.casesOn`](../frontier/RootQuery.lean#L93-L99) | §23 |
| [`Flat.RootQuery.Trace.rec`](../frontier/RootQuery.lean#L93-L99) | §23 |
| [`Flat.RootQuery.Trace.recOn`](../frontier/RootQuery.lean#L93-L99) | §23 |
| [`Flat.RootQuery.Trace.flowSpec`](../frontier/RootQuery.lean#L95) | §23 |
| [`Flat.RootQuery.Trace.path`](../frontier/RootQuery.lean#L96) | §23 |
| [`Flat.RootQuery.Computed.mk`](../frontier/RootQuery.lean#L101) | §23 |
| [`Flat.RootQuery.Computed`](../frontier/RootQuery.lean#L101-L109) | §23 |
| [`Flat.RootQuery.Computed.casesOn`](../frontier/RootQuery.lean#L101-L109) | §23 |
| [`Flat.RootQuery.Computed.rec`](../frontier/RootQuery.lean#L101-L109) | §23 |
| [`Flat.RootQuery.Computed.recOn`](../frontier/RootQuery.lean#L101-L109) | §23 |
| [`Flat.RootQuery.Computed.budget`](../frontier/RootQuery.lean#L103) | §23 |
| [`Flat.RootQuery.Computed.words`](../frontier/RootQuery.lean#L104) | §23 |
| [`Flat.RootQuery.Computed.graph`](../frontier/RootQuery.lean#L105) | §23 |
| [`Flat.RootQuery.Computed.keep`](../frontier/RootQuery.lean#L106) | §23 |
| [`Flat.RootQuery.Computed.result`](../frontier/RootQuery.lean#L107) | §23 |
| [`Flat.RootQuery.Computed.trace`](../frontier/RootQuery.lean#L109) | §23 |
| [`Flat.RootQuery.execute`](../frontier/RootQuery.lean#L111-L135) · [statement](../frontier/RootQuery.lean#L111-L113) · [proof](../frontier/RootQuery.lean#L114-L135) | [rootquery L12](rootquery.tex#L12), [rootquery L24](rootquery.tex#L24) |
| [`Flat.RootQuery.Computed.read`](../frontier/RootQuery.lean#L139-L148) · [statement](../frontier/RootQuery.lean#L139-L140) · [proof](../frontier/RootQuery.lean#L141-L148) | [rootquery L12](rootquery.tex#L12), [rootquery L24](rootquery.tex#L24) |
| [`Flat.RootQuery.Computed.at_root`](../frontier/RootQuery.lean#L150-L154) · [statement](../frontier/RootQuery.lean#L150-L152) · [proof](../frontier/RootQuery.lean#L153-L154) | [rootquery L12](rootquery.tex#L12), [rootquery L24](rootquery.tex#L24) |

### [QueryRounds](../frontier/QueryRounds.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.QueryRounds.flag`](../frontier/QueryRounds.lean#L27-L29) · [statement](../frontier/QueryRounds.lean#L27-L28) · [proof](../frontier/QueryRounds.lean#L29) | [queryrounds L57](queryrounds.tex#L57) |
| [`Flat.QueryRounds.Ports.mk`](../frontier/QueryRounds.lean#L33) | §23 |
| [`Flat.QueryRounds.Ports`](../frontier/QueryRounds.lean#L33-L42) | [queryrounds L3](queryrounds.tex#L3) |
| [`Flat.QueryRounds.Ports.casesOn`](../frontier/QueryRounds.lean#L33-L42) | §23 |
| [`Flat.QueryRounds.Ports.rec`](../frontier/QueryRounds.lean#L33-L42) | §23 |
| [`Flat.QueryRounds.Ports.recOn`](../frontier/QueryRounds.lean#L33-L42) | §23 |
| [`Flat.QueryRounds.Ports.beginLoop`](../frontier/QueryRounds.lean#L35) | §23 |
| [`Flat.QueryRounds.Ports.query`](../frontier/QueryRounds.lean#L36) | §23 |
| [`Flat.QueryRounds.Ports.root`](../frontier/QueryRounds.lean#L37) | §23 |
| [`Flat.QueryRounds.Ports.branch`](../frontier/QueryRounds.lean#L38) | §23 |
| [`Flat.QueryRounds.Ports.region`](../frontier/QueryRounds.lean#L40) | §23 |
| [`Flat.QueryRounds.Ports.answer`](../frontier/QueryRounds.lean#L41) | §23 |
| [`Flat.QueryRounds.Ports.reply`](../frontier/QueryRounds.lean#L42) | §23 |
| [`Flat.QueryRounds.Ports.inputs`](../frontier/QueryRounds.lean#L44-L47) · [statement](../frontier/QueryRounds.lean#L44-L45) · [proof](../frontier/QueryRounds.lean#L46-L47) | [queryrounds L12](queryrounds.tex#L12), [queryrounds L21](queryrounds.tex#L21) |
| [`Flat.QueryRounds.Ports.called`](../frontier/QueryRounds.lean#L49-L51) · [statement](../frontier/QueryRounds.lean#L49-L50) · [proof](../frontier/QueryRounds.lean#L51) | [queryrounds L12](queryrounds.tex#L12), [queryrounds L21](queryrounds.tex#L21) |
| [`Flat.QueryRounds.Ports.keep`](../frontier/QueryRounds.lean#L53-L54) · [statement](../frontier/QueryRounds.lean#L53-L54) · [proof](../frontier/QueryRounds.lean#L54) | §23 |
| [`Flat.QueryRounds.Ports.decoded`](../frontier/QueryRounds.lean#L58-L70) · [statement](../frontier/QueryRounds.lean#L58-L68) · [proof](../frontier/QueryRounds.lean#L69-L70) | [queryrounds L12](queryrounds.tex#L12), [queryrounds L21](queryrounds.tex#L21) |
| [`Flat.QueryRounds.ports`](../frontier/QueryRounds.lean#L72-L83) (private) · [statement](../frontier/QueryRounds.lean#L72-L75) · [proof](../frontier/QueryRounds.lean#L76-L83) | §23 |
| [`Flat.QueryRounds.Trace`](../frontier/QueryRounds.lean#L87-L115) | [queryrounds L3](queryrounds.tex#L3) |
| [`Flat.QueryRounds.Trace.casesOn`](../frontier/QueryRounds.lean#L87-L115) | §23 |
| [`Flat.QueryRounds.Trace.rec`](../frontier/QueryRounds.lean#L87-L115) | §23 |
| [`Flat.QueryRounds.Trace.recOn`](../frontier/QueryRounds.lean#L87-L115) | §23 |
| [`Flat.QueryRounds.Trace.exhausted`](../frontier/QueryRounds.lean#L89-L93) | §23 |
| [`Flat.QueryRounds.Trace.failure`](../frontier/QueryRounds.lean#L94-L102) | §23 |
| [`Flat.QueryRounds.Trace.selected`](../frontier/QueryRounds.lean#L103-L108) | §23 |
| [`Flat.QueryRounds.Trace.again`](../frontier/QueryRounds.lean#L109-L115) | §23 |
| [`Flat.QueryRounds.Trace.correct`](../frontier/QueryRounds.lean#L117-L139) · [statement](../frontier/QueryRounds.lean#L117-L118) · [proof](../frontier/QueryRounds.lean#L119-L139) | [queryrounds L37](queryrounds.tex#L37), [queryrounds L47](queryrounds.tex#L47) |
| [`Flat.QueryRounds.Trace.preserve`](../frontier/QueryRounds.lean#L141-L150) · [statement](../frontier/QueryRounds.lean#L141-L143) · [proof](../frontier/QueryRounds.lean#L144-L150) | [queryrounds L64](queryrounds.tex#L64) |
| [`Flat.QueryRounds.Trace.exit`](../frontier/QueryRounds.lean#L152-L160) · [statement](../frontier/QueryRounds.lean#L152-L155) · [proof](../frontier/QueryRounds.lean#L156-L160) | [queryrounds L66](queryrounds.tex#L66) |
| [`Flat.QueryRounds.liftTrace`](../frontier/QueryRounds.lean#L164-L191) · [statement](../frontier/QueryRounds.lean#L164-L167) · [proof](../frontier/QueryRounds.lean#L168-L191) | [queryrounds L53](queryrounds.tex#L53) |
| [`Flat.QueryRounds.charge`](../frontier/QueryRounds.lean#L194) | §23 |
| [`Flat.QueryRounds.charge_le`](../frontier/QueryRounds.lean#L196-L197) · [statement](../frontier/QueryRounds.lean#L196-L197) · [proof](../frontier/QueryRounds.lean#L197) | [queryrounds L37](queryrounds.tex#L37), [queryrounds L47](queryrounds.tex#L47) |
| [`Flat.QueryRounds.Continuation`](../frontier/QueryRounds.lean#L199-L205) | §23 |
| [`Flat.QueryRounds.Started.mk`](../frontier/QueryRounds.lean#L207) | §23 |
| [`Flat.QueryRounds.Started`](../frontier/QueryRounds.lean#L207-L213) | §23 |
| [`Flat.QueryRounds.Started.casesOn`](../frontier/QueryRounds.lean#L207-L213) | §23 |
| [`Flat.QueryRounds.Started.rec`](../frontier/QueryRounds.lean#L207-L213) | §23 |
| [`Flat.QueryRounds.Started.recOn`](../frontier/QueryRounds.lean#L207-L213) | §23 |
| [`Flat.QueryRounds.Started.words`](../frontier/QueryRounds.lean#L208) | §23 |
| [`Flat.QueryRounds.Started.graph`](../frontier/QueryRounds.lean#L209) | §23 |
| [`Flat.QueryRounds.Started.keep`](../frontier/QueryRounds.lean#L210) | §23 |
| [`Flat.QueryRounds.Started.dag`](../frontier/QueryRounds.lean#L211) | §23 |
| [`Flat.QueryRounds.Started.trace`](../frontier/QueryRounds.lean#L213) | §23 |
| [`Flat.QueryRounds.Started.ready`](../frontier/QueryRounds.lean#L215-L226) · [statement](../frontier/QueryRounds.lean#L215-L217) · [proof](../frontier/QueryRounds.lean#L218-L226) | §23 |
| [`Flat.QueryRounds.lift`](../frontier/QueryRounds.lean#L228-L247) · [statement](../frontier/QueryRounds.lean#L228-L230) · [proof](../frontier/QueryRounds.lean#L231-L247) | §23 |
| [`Flat.QueryRounds.execute`](../frontier/QueryRounds.lean#L249-L253) · [statement](../frontier/QueryRounds.lean#L249-L251) · [proof](../frontier/QueryRounds.lean#L252-L253) | [queryrounds L37](queryrounds.tex#L37), [queryrounds L47](queryrounds.tex#L47) |

### [Timeline](../frontier/Timeline.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.plans`](../frontier/Timeline.lean#L17-L18) | §23 |
| [`Flat.Slots.Published`](../frontier/Timeline.lean#L20-L23) | §23 |
| [`Flat.Slots.plans_spec`](../frontier/Timeline.lean#L25-L47) · [statement](../frontier/Timeline.lean#L25-L29) · [proof](../frontier/Timeline.lean#L30-L47) | [schedule L88](schedule.tex#L88) |
| [`Flat.Slots.afterSplit`](../frontier/Timeline.lean#L52-L57) | §23 |
| [`Flat.Slots.Outputs`](../frontier/Timeline.lean#L59-L65) | §23 |
| [`Flat.Slots.launch`](../frontier/Timeline.lean#L67-L90) · [statement](../frontier/Timeline.lean#L67-L72) · [proof](../frontier/Timeline.lean#L73-L90) | [schedule L91](schedule.tex#L91) |
| [`Flat.Slots.Path`](../frontier/Timeline.lean#L96-L125) | [schedule L3](schedule.tex#L3) |
| [`Flat.Slots.Path.casesOn`](../frontier/Timeline.lean#L96-L125) | §23 |
| [`Flat.Slots.Path.rec`](../frontier/Timeline.lean#L96-L125) | §23 |
| [`Flat.Slots.Path.recOn`](../frontier/Timeline.lean#L96-L125) | §23 |
| [`Flat.Slots.Path.move`](../frontier/Timeline.lean#L97) | §23 |
| [`Flat.Slots.Path.leaf`](../frontier/Timeline.lean#L98) | §23 |
| [`Flat.Slots.Path.right`](../frontier/Timeline.lean#L99) | §23 |
| [`Flat.Slots.Path.halt`](../frontier/Timeline.lean#L100) | §23 |
| [`Flat.Slots.Path.plan`](../frontier/Timeline.lean#L101-L105) | §23 |
| [`Flat.Slots.Path.children`](../frontier/Timeline.lean#L106-L111) | §23 |
| [`Flat.Slots.Path.reject`](../frontier/Timeline.lean#L112-L115) | §23 |
| [`Flat.Slots.Path.join`](../frontier/Timeline.lean#L116-L121) | §23 |
| [`Flat.Slots.Path.seq`](../frontier/Timeline.lean#L122-L123) | §23 |
| [`Flat.Slots.Path.mono`](../frontier/Timeline.lean#L124-L125) | §23 |
| [`Flat.Slots.Target`](../frontier/Timeline.lean#L127-L129) | §23 |
| [`Flat.Slots.Works`](../frontier/Timeline.lean#L131-L132) | §23 |

### [Visit](../frontier/Visit.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.visit`](../frontier/Visit.lean#L12-L32) · [statement](../frontier/Visit.lean#L12-L19) · [proof](../frontier/Visit.lean#L20-L32) | [schedule L53](schedule.tex#L53) |
| [`Flat.Slots.children`](../frontier/Visit.lean#L38-L40) | §23 |
| [`Flat.Slots.siblings`](../frontier/Visit.lean#L44-L104) · [statement](../frontier/Visit.lean#L44-L53) · [proof](../frontier/Visit.lean#L54-L104) | [schedule L30](schedule.tex#L30), [schedule L40](schedule.tex#L40) |

### [Archive](../frontier/Archive.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.archive`](../frontier/Archive.lean#L12-L55) · [statement](../frontier/Archive.lean#L12-L17) · [proof](../frontier/Archive.lean#L18-L55) | [schedule L30](schedule.tex#L30), [schedule L40](schedule.tex#L40) |
| [`Flat.Slots.finish`](../frontier/Archive.lean#L60-L98) · [statement](../frontier/Archive.lean#L60-L67) · [proof](../frontier/Archive.lean#L68-L98) | [schedule L30](schedule.tex#L30), [schedule L40](schedule.tex#L40) |

### [Schedule](../frontier/Schedule.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.leaf`](../frontier/Schedule.lean#L16-L25) · [statement](../frontier/Schedule.lean#L16-L18) · [proof](../frontier/Schedule.lean#L19-L25) | §23 |
| [`Flat.Slots.cheap`](../frontier/Schedule.lean#L27-L33) · [statement](../frontier/Schedule.lean#L27-L28) · [proof](../frontier/Schedule.lean#L29-L33) | [schedule L100](schedule.tex#L100) |
| [`Flat.Slots.subkey`](../frontier/Schedule.lean#L35-L36) | §23 |
| [`Flat.Slots.subnames`](../frontier/Schedule.lean#L38-L40) · [statement](../frontier/Schedule.lean#L38-L39) · [proof](../frontier/Schedule.lean#L40) | §23 |
| [`Flat.Slots.fork`](../frontier/Schedule.lean#L42-L81) · [statement](../frontier/Schedule.lean#L42-L50) · [proof](../frontier/Schedule.lean#L51-L81) | [schedule L70](schedule.tex#L70), [schedule L80](schedule.tex#L80) |
| [`Flat.Slots.schedule`](../frontier/Schedule.lean#L83-L138) · [statement](../frontier/Schedule.lean#L83-L86) · [proof](../frontier/Schedule.lean#L87-L138) | [schedule L70](schedule.tex#L70), [schedule L80](schedule.tex#L80) |

### [Account](../frontier/Account.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.high`](../frontier/Account.lean#L8-L14) · [statement](../frontier/Account.lean#L8-L9) · [proof](../frontier/Account.lean#L10-L14) | [schedule L128](schedule.tex#L128) |
| [`Flat.Slots.root_path`](../frontier/Account.lean#L16-L36) · [statement](../frontier/Account.lean#L16-L21) · [proof](../frontier/Account.lean#L22-L36) | §23 |
| [`Flat.Slots.total`](../frontier/Account.lean#L40-L42) | §23 |
| [`Flat.Slots.total_le`](../frontier/Account.lean#L44-L55) · [statement](../frontier/Account.lean#L44-L45) · [proof](../frontier/Account.lean#L46-L55) | [schedule L142](schedule.tex#L142) |
| [`Flat.Slots.deadline`](../frontier/Account.lean#L57-L71) · [statement](../frontier/Account.lean#L57-L58) · [proof](../frontier/Account.lean#L59-L71) | [schedule L107](schedule.tex#L107), [schedule L123](schedule.tex#L123) |

### [Joint](../frontier/Joint.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Slots.answer`](../frontier/Joint.lean#L13-L14) | §23 |
| [`Flat.Slots.readback`](../frontier/Joint.lean#L16-L25) · [statement](../frontier/Joint.lean#L16-L17) · [proof](../frontier/Joint.lean#L18-L25) | [schedule L107](schedule.tex#L107), [schedule L123](schedule.tex#L123) |
| [`Flat.Slots.joint`](../frontier/Joint.lean#L27-L55) · [statement](../frontier/Joint.lean#L27-L44) · [proof](../frontier/Joint.lean#L45-L55) | [guide L170](guide.tex#L170), [schedule L107](schedule.tex#L107), [schedule L123](schedule.tex#L123) |

### [Dedup](../frontier/Dedup.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Dedup.input`](../frontier/Dedup.lean#L19-L20) | [dedup L3](dedup.tex#L3) |
| [`Flat.Dedup.cost`](../frontier/Dedup.lean#L22) | §23 |
| [`Flat.Dedup.program`](../frontier/Dedup.lean#L27-L40) | [dedup L3](dedup.tex#L3) |
| [`Flat.Dedup.fixed`](../frontier/Dedup.lean#L42-L45) · [statement](../frontier/Dedup.lean#L42) · [proof](../frontier/Dedup.lean#L43-L45) | [dedup L24](dedup.tex#L24) |
| [`Flat.Dedup.regs`](../frontier/Dedup.lean#L47-L48) | §23 |
| [`Flat.Dedup.Run`](../frontier/Dedup.lean#L50-L51) (private) | §23 |
| [`Flat.Dedup.assign`](../frontier/Dedup.lean#L54-L57) (private) · [statement](../frontier/Dedup.lean#L54-L56) · [proof](../frontier/Dedup.lean#L57) | §23 |
| [`Flat.Dedup.get`](../frontier/Dedup.lean#L59-L63) (private) · [statement](../frontier/Dedup.lean#L59-L61) · [proof](../frontier/Dedup.lean#L62-L63) | §23 |
| [`Flat.Dedup.copyReg`](../frontier/Dedup.lean#L65-L68) (private) · [statement](../frontier/Dedup.lean#L65-L67) · [proof](../frontier/Dedup.lean#L68) | §23 |
| [`Flat.Dedup.calcWord`](../frontier/Dedup.lean#L70-L75) (private) · [statement](../frontier/Dedup.lean#L70-L73) · [proof](../frontier/Dedup.lean#L74-L75) | §23 |
| [`Flat.Dedup.last`](../frontier/Dedup.lean#L77-L80) (private) · [statement](../frontier/Dedup.lean#L77-L78) · [proof](../frontier/Dedup.lean#L79-L80) | §23 |
| [`Flat.Dedup.store`](../frontier/Dedup.lean#L83-L85) (private) · [statement](../frontier/Dedup.lean#L83-L84) · [proof](../frontier/Dedup.lean#L85) | §23 |
| [`Flat.Dedup.skip`](../frontier/Dedup.lean#L87-L91) (private) · [statement](../frontier/Dedup.lean#L87-L88) · [proof](../frontier/Dedup.lean#L89-L91) | §23 |
| [`Flat.Dedup.test`](../frontier/Dedup.lean#L93-L97) (private) · [statement](../frontier/Dedup.lean#L93-L94) · [proof](../frontier/Dedup.lean#L95-L97) | §23 |
| [`Flat.Dedup.setup`](../frontier/Dedup.lean#L99-L118) (private) · [statement](../frontier/Dedup.lean#L99-L103) · [proof](../frontier/Dedup.lean#L104-L118) | §23 |
| [`Flat.Dedup.addr`](../frontier/Dedup.lean#L120) | §23 |
| [`Flat.Dedup.addr_lt`](../frontier/Dedup.lean#L122-L126) · [statement](../frontier/Dedup.lean#L122) · [proof](../frontier/Dedup.lean#L123-L126) | §23 |
| [`Flat.Dedup.addr_inj`](../frontier/Dedup.lean#L128-L141) · [statement](../frontier/Dedup.lean#L128) · [proof](../frontier/Dedup.lean#L129-L141) | [dedup L39](dedup.tex#L39) |
| [`Flat.Dedup.fetch`](../frontier/Dedup.lean#L143-L160) (private) · [statement](../frontier/Dedup.lean#L143-L146) · [proof](../frontier/Dedup.lean#L147-L160) | §23 |
| [`Flat.Dedup.emitMem`](../frontier/Dedup.lean#L162-L163) (private) | §23 |
| [`Flat.Dedup.emit`](../frontier/Dedup.lean#L165-L179) (private) · [statement](../frontier/Dedup.lean#L165-L167) · [proof](../frontier/Dedup.lean#L168-L179) | §23 |
| [`Flat.Dedup.Marked`](../frontier/Dedup.lean#L181-L182) (private) | §23 |
| [`Flat.Dedup.mark`](../frontier/Dedup.lean#L184-L192) (private) · [statement](../frontier/Dedup.lean#L184-L185) · [proof](../frontier/Dedup.lean#L186-L192) | §23 |
| [`Flat.Dedup.below`](../frontier/Dedup.lean#L194-L198) (private) · [statement](../frontier/Dedup.lean#L194-L195) · [proof](../frontier/Dedup.lean#L196-L198) | §23 |
| [`Flat.Dedup.scan`](../frontier/Dedup.lean#L202-L255) (private) · [statement](../frontier/Dedup.lean#L202-L210) · [proof](../frontier/Dedup.lean#L211-L255) | §23 |
| [`Flat.Dedup.room`](../frontier/Dedup.lean#L257-L268) · [statement](../frontier/Dedup.lean#L257-L259) · [proof](../frontier/Dedup.lean#L260-L268) | [dedup L51](dedup.tex#L51) |
| [`Flat.Dedup.memory`](../frontier/Dedup.lean#L270) | §23 |
| [`Flat.Dedup.input_fits`](../frontier/Dedup.lean#L272-L297) · [statement](../frontier/Dedup.lean#L272-L273) · [proof](../frontier/Dedup.lean#L274-L297) | §23 |
| [`Flat.Dedup.clear`](../frontier/Dedup.lean#L299-L310) (private) · [statement](../frontier/Dedup.lean#L299-L300) · [proof](../frontier/Dedup.lean#L301-L310) | [dedup L32](dedup.tex#L32) |
| [`Flat.Dedup.input_block`](../frontier/Dedup.lean#L312-L319) · [statement](../frontier/Dedup.lean#L312-L313) · [proof](../frontier/Dedup.lean#L314-L319) | [dedup L28](dedup.tex#L28) |
| [`Flat.Dedup.bounded`](../frontier/Dedup.lean#L321-L323) · [statement](../frontier/Dedup.lean#L321-L323) · [proof](../frontier/Dedup.lean#L323) | [dedup L53](dedup.tex#L53) |
| [`Flat.Dedup.Prepared.mk`](../frontier/Dedup.lean#L325) | §23 |
| [`Flat.Dedup.Prepared`](../frontier/Dedup.lean#L325-L335) | §23 |
| [`Flat.Dedup.Prepared.casesOn`](../frontier/Dedup.lean#L325-L335) | §23 |
| [`Flat.Dedup.Prepared.rec`](../frontier/Dedup.lean#L325-L335) | §23 |
| [`Flat.Dedup.Prepared.recOn`](../frontier/Dedup.lean#L325-L335) | §23 |
| [`Flat.Dedup.Prepared.trace`](../frontier/Dedup.lean#L327) | §23 |
| [`Flat.Dedup.Prepared.output`](../frontier/Dedup.lean#L332) | §23 |
| [`Flat.Dedup.Prepared.preserved`](../frontier/Dedup.lean#L333) | §23 |
| [`Flat.Dedup.Prepared.header`](../frontier/Dedup.lean#L334) | §23 |
| [`Flat.Dedup.Prepared.length`](../frontier/Dedup.lean#L335) | §23 |
| [`Flat.Dedup.Prepared.words`](../frontier/Dedup.lean#L337-L339) · [statement](../frontier/Dedup.lean#L337) · [proof](../frontier/Dedup.lean#L338-L339) | §23 |
| [`Flat.Dedup.Prepared.halt`](../frontier/Dedup.lean#L341-L351) · [statement](../frontier/Dedup.lean#L341-L343) · [proof](../frontier/Dedup.lean#L344-L351) | [dedup L14](dedup.tex#L14), [dedup L22](dedup.tex#L22) |
| [`Flat.Dedup.cost_le`](../frontier/Dedup.lean#L353-L354) · [statement](../frontier/Dedup.lean#L353) · [proof](../frontier/Dedup.lean#L354) | §23 |
| [`Flat.Dedup.Prepared.cost_le`](../frontier/Dedup.lean#L356-L357) · [statement](../frontier/Dedup.lean#L356-L357) · [proof](../frontier/Dedup.lean#L357) | [dedup L14](dedup.tex#L14), [dedup L22](dedup.tex#L22) |
| [`Flat.Dedup.execute`](../frontier/Dedup.lean#L359-L373) · [statement](../frontier/Dedup.lean#L359-L360) · [proof](../frontier/Dedup.lean#L361-L373) | [dedup L14](dedup.tex#L14), [dedup L22](dedup.tex#L22) |

### [Raw](../frontier/Raw.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Raw.header`](../frontier/Raw.lean#L16) | §23 |
| [`Flat.Raw.bank`](../frontier/Raw.lean#L18-L19) | §23 |
| [`Flat.Raw.controller`](../frontier/Raw.lean#L21-L49) · [statement](../frontier/Raw.lean#L21-L28) · [proof](../frontier/Raw.lean#L29-L49) | [raw L8](raw.tex#L8), [raw L16](raw.tex#L16) |
| [`Flat.Raw.diagonal`](../frontier/Raw.lean#L51-L52) | §23 |
| [`Flat.Raw.Built.mk`](../frontier/Raw.lean#L54) | §23 |
| [`Flat.Raw.Built`](../frontier/Raw.lean#L54-L58) | §23 |
| [`Flat.Raw.Built.casesOn`](../frontier/Raw.lean#L54-L58) | §23 |
| [`Flat.Raw.Built.rec`](../frontier/Raw.lean#L54-L58) | §23 |
| [`Flat.Raw.Built.recOn`](../frontier/Raw.lean#L54-L58) | §23 |
| [`Flat.Raw.Built.trace`](../frontier/Raw.lean#L55) | §23 |
| [`Flat.Raw.build`](../frontier/Raw.lean#L60-L87) · [statement](../frontier/Raw.lean#L60-L62) · [proof](../frontier/Raw.lean#L63-L87) | [raw L8](raw.tex#L8), [raw L16](raw.tex#L16) |
| [`Flat.Raw.path`](../frontier/Raw.lean#L89-L107) · [statement](../frontier/Raw.lean#L89-L93) · [proof](../frontier/Raw.lean#L94-L107) | [raw L8](raw.tex#L8), [raw L16](raw.tex#L16) |
| [`Flat.Raw.total`](../frontier/Raw.lean#L110-L112) | §23 |
| [`Flat.Raw.deadline`](../frontier/Raw.lean#L114-L123) · [statement](../frontier/Raw.lean#L114-L115) · [proof](../frontier/Raw.lean#L116-L123) | [raw L34](raw.tex#L34), [raw L44](raw.tex#L44) |
| [`Flat.Raw.minimum`](../frontier/Raw.lean#L125-L133) · [statement](../frontier/Raw.lean#L125-L128) · [proof](../frontier/Raw.lean#L129-L133) | [raw L34](raw.tex#L34), [raw L44](raw.tex#L44) |
| [`Flat.Raw.solver`](../frontier/Raw.lean#L138-L172) · [statement](../frontier/Raw.lean#L138-L160) · [proof](../frontier/Raw.lean#L161-L172) | [guide L169](guide.tex#L169), [raw L34](raw.tex#L34), [raw L44](raw.tex#L44) |

## [24. A complete search on the word RAM](search.tex)

### [RamRelax](../DFVS/RamRelax.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Indexed.Relax.deletions`](../DFVS/RamRelax.lean#L16) | §24 |
| [`Indexed.Relax.mem_deletions`](../DFVS/RamRelax.lean#L18-L19) · [statement](../DFVS/RamRelax.lean#L18-L19) · [proof](../DFVS/RamRelax.lean#L19) | §24 |
| [`Indexed.Relax.Feasible`](../DFVS/RamRelax.lean#L21-L22) | §24 |
| [`Indexed.Relax.Good`](../DFVS/RamRelax.lean#L24-L25) | §24 |
| [`Indexed.Relax.Inv.mk`](../DFVS/RamRelax.lean#L27) | §24 |
| [`Indexed.Relax.Inv`](../DFVS/RamRelax.lean#L27-L30) | [relax L90](relax.tex#L90) |
| [`Indexed.Relax.Inv.casesOn`](../DFVS/RamRelax.lean#L27-L30) | §24 |
| [`Indexed.Relax.Inv.rec`](../DFVS/RamRelax.lean#L27-L30) | §24 |
| [`Indexed.Relax.Inv.recOn`](../DFVS/RamRelax.lean#L27-L30) | §24 |
| [`Indexed.Relax.Inv.small`](../DFVS/RamRelax.lean#L28) | §24 |
| [`Indexed.Relax.Inv.upper`](../DFVS/RamRelax.lean#L29) | §24 |
| [`Indexed.Relax.deletions_get`](../DFVS/RamRelax.lean#L34-L37) · [statement](../DFVS/RamRelax.lean#L34-L35) · [proof](../DFVS/RamRelax.lean#L36-L37) | §24 |
| [`Indexed.Relax.Good.feasible`](../DFVS/RamRelax.lean#L39-L48) · [statement](../DFVS/RamRelax.lean#L39) · [proof](../DFVS/RamRelax.lean#L40-L48) | [relax L16](relax.tex#L16) |
| [`Indexed.Relax.witness`](../DFVS/RamRelax.lean#L52-L66) · [statement](../DFVS/RamRelax.lean#L52-L53) · [proof](../DFVS/RamRelax.lean#L54-L66) | §24 |
| [`Indexed.Relax.initial`](../DFVS/RamRelax.lean#L68-L75) · [statement](../DFVS/RamRelax.lean#L68) · [proof](../DFVS/RamRelax.lean#L69-L75) | [relax L100](relax.tex#L100), [relax L107](relax.tex#L107) |
| [`Indexed.Relax.labels`](../DFVS/RamRelax.lean#L77) | [relax L90](relax.tex#L90) |
| [`Indexed.Relax.deletions_labels`](../DFVS/RamRelax.lean#L79-L81) · [statement](../DFVS/RamRelax.lean#L79) · [proof](../DFVS/RamRelax.lean#L80-L81) | §24 |
| [`Indexed.Relax.labels_insert`](../DFVS/RamRelax.lean#L83-L88) · [statement](../DFVS/RamRelax.lean#L83-L84) · [proof](../DFVS/RamRelax.lean#L85-L88) | [relax L92](relax.tex#L92) |
| [`Indexed.Relax.labels_le`](../DFVS/RamRelax.lean#L90-L92) · [statement](../DFVS/RamRelax.lean#L90) · [proof](../DFVS/RamRelax.lean#L91-L92) | §24 |
| [`Indexed.Relax.feasible_labels`](../DFVS/RamRelax.lean#L94-L95) · [statement](../DFVS/RamRelax.lean#L94-L95) · [proof](../DFVS/RamRelax.lean#L95) | §24 |
| [`Indexed.Relax.raiseAt`](../DFVS/RamRelax.lean#L97) | [relax L90](relax.tex#L90) |
| [`Indexed.Relax.deletions_raiseAt`](../DFVS/RamRelax.lean#L99-L105) · [statement](../DFVS/RamRelax.lean#L99-L100) · [proof](../DFVS/RamRelax.lean#L101-L105) | [relax L119](relax.tex#L119) |
| [`Indexed.Relax.feasible_raiseAt`](../DFVS/RamRelax.lean#L107-L109) · [statement](../DFVS/RamRelax.lean#L107-L108) · [proof](../DFVS/RamRelax.lean#L109) | [relax L119](relax.tex#L119) |
| [`Indexed.Relax.lower_bound`](../DFVS/RamRelax.lean#L111-L116) (private) · [statement](../DFVS/RamRelax.lean#L111-L112) · [proof](../DFVS/RamRelax.lean#L113-L116) | §24 |
| [`Indexed.Relax.Inv.reject`](../DFVS/RamRelax.lean#L119-L124) · [statement](../DFVS/RamRelax.lean#L119-L120) · [proof](../DFVS/RamRelax.lean#L121-L124) | [relax L100](relax.tex#L100), [relax L107](relax.tex#L107) |
| [`Indexed.Relax.Inv.raiseAt`](../DFVS/RamRelax.lean#L127-L141) · [statement](../DFVS/RamRelax.lean#L127-L128) · [proof](../DFVS/RamRelax.lean#L129-L141) | [relax L100](relax.tex#L100), [relax L107](relax.tex#L107) |
| [`Indexed.Relax.sum_lt`](../DFVS/RamRelax.lean#L143-L150) · [statement](../DFVS/RamRelax.lean#L143-L144) · [proof](../DFVS/RamRelax.lean#L145-L150) | [relax L140](relax.tex#L140) |
| [`Indexed.Relax.room`](../DFVS/RamRelax.lean#L152) | §24 |
| [`Indexed.Relax.room_le`](../DFVS/RamRelax.lean#L154) · [statement](../DFVS/RamRelax.lean#L154) · [proof](../DFVS/RamRelax.lean#L154) | [relax L131](relax.tex#L131), [relax L136](relax.tex#L136) |
| [`Indexed.Relax.Inv.sum_le`](../DFVS/RamRelax.lean#L156-L159) · [statement](../DFVS/RamRelax.lean#L156) · [proof](../DFVS/RamRelax.lean#L157-L159) | §24 |
| [`Indexed.Relax.room_lt`](../DFVS/RamRelax.lean#L161-L166) · [statement](../DFVS/RamRelax.lean#L161-L162) · [proof](../DFVS/RamRelax.lean#L163-L166) | [relax L131](relax.tex#L131), [relax L136](relax.tex#L136) |
| [`Indexed.Relax.leaves`](../DFVS/RamRelax.lean#L176-L179) | [relax L55](relax.tex#L55) |
| [`Indexed.Relax.leaves_zero`](../DFVS/RamRelax.lean#L181-L184) · [statement](../DFVS/RamRelax.lean#L181) · [proof](../DFVS/RamRelax.lean#L182-L184) | §24 |
| [`Indexed.Relax.leaves_pos`](../DFVS/RamRelax.lean#L186-L192) · [statement](../DFVS/RamRelax.lean#L186) · [proof](../DFVS/RamRelax.lean#L187-L192) | §24 |
| [`Indexed.Relax.leaves_eq`](../DFVS/RamRelax.lean#L194-L206) · [statement](../DFVS/RamRelax.lean#L194) · [proof](../DFVS/RamRelax.lean#L195-L206) | [relax L66](relax.tex#L66), [relax L75](relax.tex#L75) |
| [`Indexed.Relax.leaves_mono`](../DFVS/RamRelax.lean#L208-L211) · [statement](../DFVS/RamRelax.lean#L208) · [proof](../DFVS/RamRelax.lean#L209-L211) | [relax L79](relax.tex#L79) |
| [`Indexed.Relax.leaves_pow`](../DFVS/RamRelax.lean#L213-L221) · [statement](../DFVS/RamRelax.lean#L213) · [proof](../DFVS/RamRelax.lean#L214-L221) | §24 |
| [`Indexed.Relax.leaves_all`](../DFVS/RamRelax.lean#L223-L226) · [statement](../DFVS/RamRelax.lean#L223) · [proof](../DFVS/RamRelax.lean#L224-L226) | [relax L66](relax.tex#L66), [relax L75](relax.tex#L75) |
| [`Indexed.Relax.leaves_poly`](../DFVS/RamRelax.lean#L228-L238) · [statement](../DFVS/RamRelax.lean#L228) · [proof](../DFVS/RamRelax.lean#L229-L238) | §24 |
| [`Indexed.Relax.leaves_bound`](../DFVS/RamRelax.lean#L240-L241) · [statement](../DFVS/RamRelax.lean#L240) · [proof](../DFVS/RamRelax.lean#L241) | [relax L66](relax.tex#L66), [relax L75](relax.tex#L75) |
| [`Indexed.Relax.Above`](../DFVS/RamRelax.lean#L255) | [relax L19](relax.tex#L19) |
| [`Indexed.Relax.Ext`](../DFVS/RamRelax.lean#L257-L258) | [relax L19](relax.tex#L19) |
| [`Indexed.Relax.Found`](../DFVS/RamRelax.lean#L260-L261) | [relax L19](relax.tex#L19) |
| [`Indexed.Relax.ext_zero`](../DFVS/RamRelax.lean#L263-L268) · [statement](../DFVS/RamRelax.lean#L263) · [proof](../DFVS/RamRelax.lean#L264-L268) | §24 |
| [`Indexed.Relax.ext_full`](../DFVS/RamRelax.lean#L270-L271) · [statement](../DFVS/RamRelax.lean#L270) · [proof](../DFVS/RamRelax.lean#L271) | [relax L32](relax.tex#L32), [relax L43](relax.tex#L43) |
| [`Indexed.Relax.ext_exhausted`](../DFVS/RamRelax.lean#L273-L279) (private) · [statement](../DFVS/RamRelax.lean#L273-L274) · [proof](../DFVS/RamRelax.lean#L275-L279) | §24 |
| [`Indexed.Relax.ext_no`](../DFVS/RamRelax.lean#L281-L282) · [statement](../DFVS/RamRelax.lean#L281) · [proof](../DFVS/RamRelax.lean#L282) | [relax L32](relax.tex#L32), [relax L43](relax.tex#L43) |
| [`Indexed.Relax.above_down`](../DFVS/RamRelax.lean#L284-L285) · [statement](../DFVS/RamRelax.lean#L284) · [proof](../DFVS/RamRelax.lean#L285) | [relax L52](relax.tex#L52) |
| [`Indexed.Relax.above_insert`](../DFVS/RamRelax.lean#L287-L292) · [statement](../DFVS/RamRelax.lean#L287-L288) · [proof](../DFVS/RamRelax.lean#L289-L292) | [relax L52](relax.tex#L52) |
| [`Indexed.Relax.ext_succ`](../DFVS/RamRelax.lean#L294-L321) · [statement](../DFVS/RamRelax.lean#L294-L297) · [proof](../DFVS/RamRelax.lean#L298-L321) | [relax L32](relax.tex#L32), [relax L43](relax.tex#L43) |

### [Search](../frontier/Search.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Search.code`](../frontier/Search.lean#L19-L44) | [search L23](search.tex#L23) |
| [`Flat.Search.fixed`](../frontier/Search.lean#L46-L49) · [statement](../frontier/Search.lean#L46) · [proof](../frontier/Search.lean#L47-L49) | [search L53](search.tex#L53) |
| [`Flat.Search.Memory`](../frontier/Search.lean#L51) | §24 |
| [`Flat.Search.Machine`](../frontier/Search.lean#L52) | §24 |
| [`Flat.Search.Post`](../frontier/Search.lean#L53) | §24 |
| [`Flat.Search.regs`](../frontier/Search.lean#L55-L56) | [search L23](search.tex#L23) |
| [`Flat.Search.To`](../frontier/Search.lean#L59-L60) | [search L50](search.tex#L50) |
| [`Flat.Search.To.stop`](../frontier/Search.lean#L64-L65) · [statement](../frontier/Search.lean#L64) · [proof](../frontier/Search.lean#L65) | §24 |
| [`Flat.Search.To.mono`](../frontier/Search.lean#L67-L69) · [statement](../frontier/Search.lean#L67) · [proof](../frontier/Search.lean#L68-L69) | §24 |
| [`Flat.Search.To.map`](../frontier/Search.lean#L71-L73) · [statement](../frontier/Search.lean#L71) · [proof](../frontier/Search.lean#L72-L73) | §24 |
| [`Flat.Search.To.bind`](../frontier/Search.lean#L75-L79) · [statement](../frontier/Search.lean#L75-L76) · [proof](../frontier/Search.lean#L77-L79) | [search L57](search.tex#L57) |
| [`Flat.Search.To.head`](../frontier/Search.lean#L81-L84) · [statement](../frontier/Search.lean#L81-L82) · [proof](../frontier/Search.lean#L83-L84) | §24 |
| [`Flat.Search.yes`](../frontier/Search.lean#L86-L90) · [statement](../frontier/Search.lean#L86-L87) · [proof](../frontier/Search.lean#L88-L90) | §24 |
| [`Flat.Search.no`](../frontier/Search.lean#L92-L96) · [statement](../frontier/Search.lean#L92-L93) · [proof](../frontier/Search.lean#L94-L96) | §24 |
| [`Flat.Search.jump`](../frontier/Search.lean#L98-L99) · [statement](../frontier/Search.lean#L98-L99) · [proof](../frontier/Search.lean#L99) | §24 |
| [`Flat.Search.op`](../frontier/Search.lean#L101-L103) · [statement](../frontier/Search.lean#L101-L102) · [proof](../frontier/Search.lean#L103) | §24 |
| [`Flat.Search._aux_Search___macroRules_DFVS_Flat_Search_tacticMatchRegs_1`](../frontier/Search.lean#L108-L114) | §24 |
| [`Flat.Search.tacticMatchRegs`](../frontier/Search.lean#L108-L114) | §24 |
| [`Flat.Search.inc`](../frontier/Search.lean#L116-L123) · [statement](../frontier/Search.lean#L116-L118) · [proof](../frontier/Search.lean#L119-L123) | §24 |
| [`Flat.Search.loadA`](../frontier/Search.lean#L125-L132) · [statement](../frontier/Search.lean#L125-L127) · [proof](../frontier/Search.lean#L128-L132) | §24 |
| [`Flat.Search.loadU`](../frontier/Search.lean#L134-L141) · [statement](../frontier/Search.lean#L134-L136) · [proof](../frontier/Search.lean#L137-L141) | §24 |
| [`Flat.Search.source`](../frontier/Search.lean#L143-L150) · [statement](../frontier/Search.lean#L143-L145) · [proof](../frontier/Search.lean#L146-L150) | §24 |
| [`Flat.Search.target`](../frontier/Search.lean#L152-L159) · [statement](../frontier/Search.lean#L152-L154) · [proof](../frontier/Search.lean#L155-L159) | §24 |
| [`Flat.Search.loadB`](../frontier/Search.lean#L161-L168) · [statement](../frontier/Search.lean#L161-L163) · [proof](../frontier/Search.lean#L164-L168) | §24 |
| [`Flat.Search.first`](../frontier/Search.lean#L170-L176) · [statement](../frontier/Search.lean#L170-L172) · [proof](../frontier/Search.lean#L173-L176) | §24 |
| [`Flat.Search.beginScan`](../frontier/Search.lean#L178-L184) · [statement](../frontier/Search.lean#L178-L180) · [proof](../frontier/Search.lean#L181-L184) | §24 |
| [`Flat.Search.raiseB`](../frontier/Search.lean#L186-L193) · [statement](../frontier/Search.lean#L186-L188) · [proof](../frontier/Search.lean#L189-L193) | §24 |
| [`Flat.Search.takeOne`](../frontier/Search.lean#L195-L202) · [statement](../frontier/Search.lean#L195-L197) · [proof](../frontier/Search.lean#L198-L202) | §24 |
| [`Flat.Search.giveOne`](../frontier/Search.lean#L204-L211) · [statement](../frontier/Search.lean#L204-L206) · [proof](../frontier/Search.lean#L207-L211) | §24 |
| [`Flat.Search.nextLimit`](../frontier/Search.lean#L213-L220) · [statement](../frontier/Search.lean#L213-L215) · [proof](../frontier/Search.lean#L216-L220) | §24 |
| [`Flat.Search.resetLimit`](../frontier/Search.lean#L222-L228) · [statement](../frontier/Search.lean#L222-L224) · [proof](../frontier/Search.lean#L225-L228) | §24 |
| [`Flat.Search.putOne`](../frontier/Search.lean#L230-L232) · [statement](../frontier/Search.lean#L230-L232) · [proof](../frontier/Search.lean#L232) | §24 |
| [`Flat.Search.putZero`](../frontier/Search.lean#L234-L236) · [statement](../frontier/Search.lean#L234-L236) · [proof](../frontier/Search.lean#L236) | §24 |
| [`Flat.Search.putRank`](../frontier/Search.lean#L238-L240) · [statement](../frontier/Search.lean#L238-L240) · [proof](../frontier/Search.lean#L240) | §24 |
| [`Flat.Search.bank`](../frontier/Search.lean#L244-L245) | §24 |
| [`Flat.Search.Bounds.mk`](../frontier/Search.lean#L247) | §24 |
| [`Flat.Search.Bounds`](../frontier/Search.lean#L247-L249) | §24 |
| [`Flat.Search.Bounds.casesOn`](../frontier/Search.lean#L247-L249) | §24 |
| [`Flat.Search.Bounds.rec`](../frontier/Search.lean#L247-L249) | §24 |
| [`Flat.Search.Bounds.recOn`](../frontier/Search.lean#L247-L249) | §24 |
| [`Flat.Search.Bounds.last`](../frontier/Search.lean#L248) | §24 |
| [`Flat.Search.Bounds.ceiling`](../frontier/Search.lean#L249) | §24 |
| [`Flat.Search.Layout.mk`](../frontier/Search.lean#L251) | §24 |
| [`Flat.Search.Layout`](../frontier/Search.lean#L251-L253) | [boot L3](boot.tex#L3) |
| [`Flat.Search.Layout.casesOn`](../frontier/Search.lean#L251-L253) | §24 |
| [`Flat.Search.Layout.rec`](../frontier/Search.lean#L251-L253) | §24 |
| [`Flat.Search.Layout.recOn`](../frontier/Search.lean#L251-L253) | §24 |
| [`Flat.Search.Layout.get`](../frontier/Search.lean#L252) | §24 |
| [`Flat.Search.Layout.arcs`](../frontier/Search.lean#L253) | §24 |
| [`Flat.Search.Layout.set`](../frontier/Search.lean#L255-L264) · [statement](../frontier/Search.lean#L255-L256) · [proof](../frontier/Search.lean#L257-L264) | [boot L13](boot.tex#L13) |
| [`Flat.Search.Ready`](../frontier/Search.lean#L267-L269) | [search L99](search.tex#L99) |
| [`Flat.Search.Back`](../frontier/Search.lean#L273-L275) | [search L99](search.tex#L99) |

### [Boot](../frontier/Boot.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Search.input`](../frontier/Boot.lean#L17-L18) | [boot L3](boot.tex#L3) |
| [`Flat.Search.bounds`](../frontier/Boot.lean#L20-L27) · [statement](../frontier/Boot.lean#L20) · [proof](../frontier/Boot.lean#L21-L27) | [boot L10](boot.tex#L10) |
| [`Flat.Search.input_fits`](../frontier/Boot.lean#L29-L32) · [statement](../frontier/Boot.lean#L29-L30) · [proof](../frontier/Boot.lean#L31-L32) | [boot L10](boot.tex#L10) |
| [`Flat.Search.start`](../frontier/Boot.lean#L35-L71) (private) · [statement](../frontier/Boot.lean#L35-L38) · [proof](../frontier/Boot.lean#L39-L71) | [boot L30](boot.tex#L30) |
| [`Flat.Search.init_regs`](../frontier/Boot.lean#L73-L75) (private) · [statement](../frontier/Boot.lean#L73-L74) · [proof](../frontier/Boot.lean#L75) | §24 |
| [`Flat.Search.fill`](../frontier/Boot.lean#L78-L100) (private) · [statement](../frontier/Boot.lean#L78-L80) · [proof](../frontier/Boot.lean#L81-L100) | [boot L34](boot.tex#L34) |
| [`Flat.Search.boot`](../frontier/Boot.lean#L102-L117) · [statement](../frontier/Boot.lean#L102-L104) · [proof](../frontier/Boot.lean#L105-L117) | [boot L16](boot.tex#L16), [boot L27](boot.tex#L27) |
| [`Flat.Search.normalized`](../frontier/Boot.lean#L120-L121) (private) | §24 |
| [`Flat.Search.advance`](../frontier/Boot.lean#L123-L131) (private) · [statement](../frontier/Boot.lean#L123-L125) · [proof](../frontier/Boot.lean#L126-L131) | §24 |
| [`Flat.Search.restoreRanks`](../frontier/Boot.lean#L133-L166) (private) · [statement](../frontier/Boot.lean#L133-L136) · [proof](../frontier/Boot.lean#L137-L166) | [boot L43](boot.tex#L43) |
| [`Flat.Search.reset`](../frontier/Boot.lean#L169-L175) · [statement](../frontier/Boot.lean#L169-L173) · [proof](../frontier/Boot.lean#L174-L175) | [boot L16](boot.tex#L16), [boot L27](boot.tex#L27) |

### [Trial](../frontier/Trial.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Search.Solved`](../frontier/Trial.lean#L17-L19) | §24 |
| [`Flat.Search.Solved.sound`](../frontier/Trial.lean#L21-L24) · [statement](../frontier/Trial.lean#L21-L22) · [proof](../frontier/Trial.lean#L23-L24) | §24 |
| [`Flat.Search.Result`](../frontier/Trial.lean#L26-L29) | §24 |
| [`Flat.Search.scan`](../frontier/Trial.lean#L31-L87) (private) · [statement](../frontier/Trial.lean#L31-L40) · [proof](../frontier/Trial.lean#L41-L87) | [search L78](search.tex#L78) |
| [`Flat.Search.work`](../frontier/Trial.lean#L89) | §24 |
| [`Flat.Search.trial`](../frontier/Trial.lean#L91-L109) · [statement](../frontier/Trial.lean#L91-L93) · [proof](../frontier/Trial.lean#L94-L109) | [search L66](search.tex#L66), [search L78](search.tex#L78) |

### [Branch](../frontier/Branch.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Search.fresh`](../frontier/Branch.lean#L15-L17) (private) · [statement](../frontier/Branch.lean#L15) · [proof](../frontier/Branch.lean#L16-L17) | §24 |
| [`Flat.Search.exhausted`](../frontier/Branch.lean#L19-L29) · [statement](../frontier/Branch.lean#L19-L21) · [proof](../frontier/Branch.lean#L22-L29) | [search L124](search.tex#L124) |
| [`Flat.Search.descend`](../frontier/Branch.lean#L31-L46) · [statement](../frontier/Branch.lean#L31-L33) · [proof](../frontier/Branch.lean#L34-L46) | [search L128](search.tex#L128) |
| [`Flat.Search.restore`](../frontier/Branch.lean#L48-L63) · [statement](../frontier/Branch.lean#L48-L50) · [proof](../frontier/Branch.lean#L51-L63) | [search L131](search.tex#L131) |
| [`Flat.Search.Subtree`](../frontier/Branch.lean#L66-L68) | §24 |
| [`Flat.Search.treeTime`](../frontier/Branch.lean#L70) | §24 |
| [`Flat.Search.treeTime_zero`](../frontier/Branch.lean#L72-L75) · [statement](../frontier/Branch.lean#L72-L73) · [proof](../frontier/Branch.lean#L74-L75) | [search L136](search.tex#L136) |
| [`Flat.Search.treeTime_succ`](../frontier/Branch.lean#L77-L84) · [statement](../frontier/Branch.lean#L77-L79) · [proof](../frontier/Branch.lean#L80-L84) | [search L136](search.tex#L136) |

### [DFS](../frontier/DFS.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Search.traversal`](../frontier/DFS.lean#L16-L52) · [statement](../frontier/DFS.lean#L16-L20) · [proof](../frontier/DFS.lean#L21-L52) | [search L107](search.tex#L107), [search L118](search.tex#L118) |
| [`Flat.Search.Final`](../frontier/DFS.lean#L56-L60) | §24 |
| [`Flat.Search.next_round`](../frontier/DFS.lean#L62-L71) · [statement](../frontier/DFS.lean#L62-L64) · [proof](../frontier/DFS.lean#L65-L71) | [search L176](search.tex#L176) |
| [`Flat.Search.last_round`](../frontier/DFS.lean#L73-L78) · [statement](../frontier/DFS.lean#L73-L74) · [proof](../frontier/DFS.lean#L75-L78) | [search L177](search.tex#L177) |
| [`Flat.Search.phase`](../frontier/DFS.lean#L80) | §24 |
| [`Flat.Search.deepen`](../frontier/DFS.lean#L82-L115) · [statement](../frontier/DFS.lean#L82-L87) · [proof](../frontier/DFS.lean#L88-L115) | [search L182](search.tex#L182) |

### [Solve](../frontier/Solve.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Search.leaf`](../frontier/Solve.lean#L17-L31) · [statement](../frontier/Solve.lean#L17-L18) · [proof](../frontier/Solve.lean#L19-L31) | [search L66](search.tex#L66), [search L78](search.tex#L78) |
| [`Flat.Search.unclip`](../frontier/Solve.lean#L33-L37) · [statement](../frontier/Solve.lean#L33) · [proof](../frontier/Solve.lean#L34-L37) | [search L179](search.tex#L179) |
| [`Flat.Search.beforeHalt`](../frontier/Solve.lean#L39) | §24 |
| [`Flat.Search.reach`](../frontier/Solve.lean#L41-L48) · [statement](../frontier/Solve.lean#L41-L43) · [proof](../frontier/Solve.lean#L44-L48) | §24 |
| [`Flat.Search.cost`](../frontier/Solve.lean#L52-L54) | §24 |
| [`Flat.Search.cost_le`](../frontier/Solve.lean#L56-L59) · [statement](../frontier/Solve.lean#L56) · [proof](../frontier/Solve.lean#L57-L59) | [search L191](search.tex#L191) |
| [`Flat.Search.output`](../frontier/Solve.lean#L61-L62) | §24 |
| [`Flat.Search.drive`](../frontier/Solve.lean#L64-L70) | [search L190](search.tex#L190) |
| [`Flat.Search.solve`](../frontier/Solve.lean#L72-L73) | [search L204](search.tex#L204) |
| [`Flat.Search.drive_prefix`](../frontier/Solve.lean#L75-L83) · [statement](../frontier/Solve.lean#L75-L76) · [proof](../frontier/Solve.lean#L77-L83) | [search L194](search.tex#L194) |
| [`Flat.Search.drive_halt`](../frontier/Solve.lean#L85-L90) · [statement](../frontier/Solve.lean#L85-L87) · [proof](../frontier/Solve.lean#L88-L90) | [search L194](search.tex#L194) |
| [`Flat.Search.correct`](../frontier/Solve.lean#L92-L97) | §24 |
| [`Flat.Search.final_output`](../frontier/Solve.lean#L99-L121) · [statement](../frontier/Solve.lean#L99-L101) · [proof](../frontier/Solve.lean#L102-L121) | [search L196](search.tex#L196) |
| [`Flat.Search.solve_spec`](../frontier/Solve.lean#L125-L139) · [statement](../frontier/Solve.lean#L125-L131) · [proof](../frontier/Solve.lean#L132-L139) | [search L154](search.tex#L154), [search L169](search.tex#L169) |
| [`Flat.Search.bounded`](../frontier/Solve.lean#L141-L143) · [statement](../frontier/Solve.lean#L141-L142) · [proof](../frontier/Solve.lean#L143) | [search L185](search.tex#L185) |

### [Guarantees](../frontier/Guarantees.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Flat.Search.address_capacity`](../frontier/Guarantees.lean#L15-L17) · [statement](../frontier/Guarantees.lean#L15) · [proof](../frontier/Guarantees.lean#L16-L17) | [search L188](search.tex#L188) |
| [`Flat.Search.fuel_bound`](../frontier/Guarantees.lean#L19-L36) (private) · [statement](../frontier/Guarantees.lean#L19-L20) · [proof](../frontier/Guarantees.lean#L21-L36) | §24 |
| [`Flat.Search.first_halt`](../frontier/Guarantees.lean#L38-L50) · [statement](../frontier/Guarantees.lean#L38-L42) · [proof](../frontier/Guarantees.lean#L43-L50) | [search L154](search.tex#L154), [search L169](search.tex#L169) |
| [`Flat.Search.accepted`](../frontier/Guarantees.lean#L52-L56) · [statement](../frontier/Guarantees.lean#L52-L53) · [proof](../frontier/Guarantees.lean#L54-L56) | [search L203](search.tex#L203), [search L214](search.tex#L214) |
| [`Flat.Search.score`](../frontier/Guarantees.lean#L58) | §24 |
| [`Flat.Search.agrees`](../frontier/Guarantees.lean#L62-L85) · [statement](../frontier/Guarantees.lean#L62-L63) · [proof](../frontier/Guarantees.lean#L64-L85) | [search L203](search.tex#L203), [search L214](search.tex#L214) |
| [`Flat.Search.binomial`](../frontier/Guarantees.lean#L88-L95) · [statement](../frontier/Guarantees.lean#L88-L92) · [proof](../frontier/Guarantees.lean#L93-L95) | [search L154](search.tex#L154), [search L169](search.tex#L169) |
| [`Flat.Search.coarse`](../frontier/Guarantees.lean#L97-L117) (private) · [statement](../frontier/Guarantees.lean#L97-L98) · [proof](../frontier/Guarantees.lean#L99-L117) | [search L214](search.tex#L214) |
| [`Flat.Search.within_deadline`](../frontier/Guarantees.lean#L122-L138) · [statement](../frontier/Guarantees.lean#L122-L124) · [proof](../frontier/Guarantees.lean#L125-L138) | [search L203](search.tex#L203), [search L214](search.tex#L214) |
| [`Flat.Search.read_halt`](../frontier/Guarantees.lean#L142-L160) · [statement](../frontier/Guarantees.lean#L142-L146) · [proof](../frontier/Guarantees.lean#L147-L160) | [search L199](search.tex#L199) |
| [`Flat.Search.halt_table`](../frontier/Guarantees.lean#L164-L172) · [statement](../frontier/Guarantees.lean#L164-L170) · [proof](../frontier/Guarantees.lean#L171-L172) | [search L154](search.tex#L154), [search L169](search.tex#L169) |
