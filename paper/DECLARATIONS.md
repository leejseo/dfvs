# Declaration index

Lean reports **3,890 declarations** in the library, including elaborator-generated names. This index covers all **1,902** with source locations. The manuscript cites **450 distinct declarations** directly. The remaining rows include local lemmas, auxiliary definitions and generated eliminators.

Each name links to its full declaration. For theorems, the statement and proof links select the corresponding lines separately. The right column links to margin tabs and inline mentions in the manuscript. For supporting declarations the section heading gives the surrounding argument. Names omit the common `DFVS.` prefix. The audit also checks declarations without source locations.

The anonymous examples in [Tests.lean](../Tests.lean) are separate from the library. Their links appear in [Section 10.3](conclusion.tex#L146) and [Section 11](ram.tex#L290).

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
| [`sweep_exists`](../DFVS/Layers.lean#L83-L90) · [statement](../DFVS/Layers.lean#L83-L84) · [proof](../DFVS/Layers.lean#L85-L90) | [algorithm L228](algorithm.tex#L228), [guide L28](guide.tex#L28), [layers L222](layers.tex#L222), [layers L233](layers.tex#L233) |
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
| [`Cut.price_projection`](../DFVS/Enumerate.lean#L125-L129) · [statement](../DFVS/Enumerate.lean#L125-L126) · [proof](../DFVS/Enumerate.lean#L127-L129) | §3 |
| [`Cut.legal_reach`](../DFVS/Enumerate.lean#L132-L134) · [statement](../DFVS/Enumerate.lean#L132) · [proof](../DFVS/Enumerate.lean#L133-L134) | §3 |
| [`Cut.to_front`](../DFVS/Enumerate.lean#L136-L142) (private) · [statement](../DFVS/Enumerate.lean#L136-L137) · [proof](../DFVS/Enumerate.lean#L138-L142) | §3 |
| [`Cut.from_front`](../DFVS/Enumerate.lean#L144-L150) (private) · [statement](../DFVS/Enumerate.lean#L144-L145) · [proof](../DFVS/Enumerate.lean#L146-L150) | §3 |
| [`Cut.front_subset`](../DFVS/Enumerate.lean#L152-L155) (private) · [statement](../DFVS/Enumerate.lean#L152) · [proof](../DFVS/Enumerate.lean#L153-L155) | §3 |
| [`Cut.legal_front`](../DFVS/Enumerate.lean#L157-L163) (private) · [statement](../DFVS/Enumerate.lean#L157-L158) · [proof](../DFVS/Enumerate.lean#L159-L163) | §3 |
| [`Cut.boundary_sep`](../DFVS/Enumerate.lean#L165-L175) · [statement](../DFVS/Enumerate.lean#L165-L166) · [proof](../DFVS/Enumerate.lean#L167-L175) | §3 |
| [`Cut.important_boundary`](../DFVS/Enumerate.lean#L177-L181) · [statement](../DFVS/Enumerate.lean#L177-L179) · [proof](../DFVS/Enumerate.lean#L180-L181) | §3 |
| [`Cut.realized`](../DFVS/Enumerate.lean#L183-L212) · [statement](../DFVS/Enumerate.lean#L183-L185) · [proof](../DFVS/Enumerate.lean#L186-L212) | [cuts L186](cuts.tex#L186) |
| [`Cut.pool`](../DFVS/Enumerate.lean#L215-L216) | §3 |
| [`Cut.pool_card`](../DFVS/Enumerate.lean#L218-L219) · [statement](../DFVS/Enumerate.lean#L218) · [proof](../DFVS/Enumerate.lean#L219) | [algorithm L43](algorithm.tex#L43) |
| [`Cut.pool_sep`](../DFVS/Enumerate.lean#L221-L223) · [statement](../DFVS/Enumerate.lean#L221) · [proof](../DFVS/Enumerate.lean#L222-L223) | §3 |
| [`Cut.important_tie`](../DFVS/Enumerate.lean#L227-L240) (private) · [statement](../DFVS/Enumerate.lean#L227-L230) · [proof](../DFVS/Enumerate.lean#L231-L240) | §3 |
| [`Cut.smallFilter`](../DFVS/Enumerate.lean#L244-L248) | §3 |
| [`Cut.smallFilter_spec`](../DFVS/Enumerate.lean#L250-L270) · [statement](../DFVS/Enumerate.lean#L250-L251) · [proof](../DFVS/Enumerate.lean#L252-L270) | [algorithm L41](algorithm.tex#L41), [guide L24](guide.tex#L24) |
| [`separators`](../DFVS/Enumerate.lean#L277-L281) | §3 |
| [`mem_separators`](../DFVS/Enumerate.lean#L283-L289) · [statement](../DFVS/Enumerate.lean#L283-L284) · [proof](../DFVS/Enumerate.lean#L285-L289) | §3 |
| [`important_count`](../DFVS/Enumerate.lean#L292-L298) · [statement](../DFVS/Enumerate.lean#L292-L294) · [proof](../DFVS/Enumerate.lean#L295-L298) | [cuts L178](cuts.tex#L178), [cuts L186](cuts.tex#L186), [guide L24](guide.tex#L24) |
| [`card_separators`](../DFVS/Enumerate.lean#L300-L303) · [statement](../DFVS/Enumerate.lean#L300-L301) · [proof](../DFVS/Enumerate.lean#L302-L303) | §3 |

### [Candidate](../DFVS/Candidate.lean)

| Lean declaration | Manuscript |
|---|---|
| [`Cut.Feasible`](../DFVS/Candidate.lean#L17-L18) | §3 |
| [`Cut.gateSides`](../DFVS/Candidate.lean#L20-L24) | [cuts L224](cuts.tex#L224) |
| [`Cut.mem_gateSides`](../DFVS/Candidate.lean#L26-L30) · [statement](../DFVS/Candidate.lean#L26-L28) · [proof](../DFVS/Candidate.lean#L29-L30) | §3 |
| [`Cut.gate_dominates`](../DFVS/Candidate.lean#L32-L44) · [statement](../DFVS/Candidate.lean#L32-L33) · [proof](../DFVS/Candidate.lean#L34-L44) | [cuts L238](cuts.tex#L238) |
| [`Cut.projected`](../DFVS/Candidate.lean#L46-L51) · [statement](../DFVS/Candidate.lean#L46-L47) · [proof](../DFVS/Candidate.lean#L48-L51) | §3 |
| [`Cut.gateSides_card`](../DFVS/Candidate.lean#L53-L63) · [statement](../DFVS/Candidate.lean#L53) · [proof](../DFVS/Candidate.lean#L54-L63) | §3 |
| [`Cut.source_clean`](../DFVS/Candidate.lean#L65-L77) (private) · [statement](../DFVS/Candidate.lean#L65-L66) · [proof](../DFVS/Candidate.lean#L67-L77) | §3 |
| [`candidate`](../DFVS/Candidate.lean#L86-L90) | §3 |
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
| [`Flow.Network.Path.fresh`](../DFVS/Path.lean#L58-L70) · [statement](../DFVS/Path.lean#L58-L59) · [proof](../DFVS/Path.lean#L60-L70) | [augment L77](augment.tex#L77) |
| [`Flow.Network.Path.fresh_move`](../DFVS/Path.lean#L72-L79) (private) · [statement](../DFVS/Path.lean#L72-L73) · [proof](../DFVS/Path.lean#L74-L79) | §4 |
| [`Flow.Network.path_of_can`](../DFVS/Path.lean#L83-L91) · [statement](../DFVS/Path.lean#L83) · [proof](../DFVS/Path.lean#L84-L91) | [flow L32](flow.tex#L32), [flow L38](flow.tex#L38) |
| [`Flow.Network.remaining`](../DFVS/Path.lean#L93-L95) | §4 |
| [`Flow.Network.residual`](../DFVS/Path.lean#L99-L100) | §4 |
| [`Flow.Network.Move.bounded`](../DFVS/Path.lean#L103-L113) (private) · [statement](../DFVS/Path.lean#L103-L104) · [proof](../DFVS/Path.lean#L105-L113) | §4 |
| [`Flow.Network.Move.crossing`](../DFVS/Path.lean#L115-L130) (private) · [statement](../DFVS/Path.lean#L115-L117) · [proof](../DFVS/Path.lean#L118-L130) | §4 |
| [`Flow.Network.Path.invariant`](../DFVS/Path.lean#L132-L142) · [statement](../DFVS/Path.lean#L132-L135) · [proof](../DFVS/Path.lean#L136-L142) | [flow L57](flow.tex#L57) |
| [`Flow.Network.Feasible`](../DFVS/Path.lean#L145-L146) | [flow L23](flow.tex#L23) |
| [`Flow.Network.zero_feasible`](../DFVS/Path.lean#L151-L153) · [statement](../DFVS/Path.lean#L151) · [proof](../DFVS/Path.lean#L152-L153) | §4 |
| [`Flow.Network.Feasible.augment`](../DFVS/Path.lean#L155-L162) · [statement](../DFVS/Path.lean#L155-L156) · [proof](../DFVS/Path.lean#L157-L162) | [flow L32](flow.tex#L32), [flow L38](flow.tex#L38) |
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
| [`Cut.Net.flowQuery_eq`](../DFVS/Network.lean#L233-L261) · [statement](../DFVS/Network.lean#L233) · [proof](../DFVS/Network.lean#L234-L261) | [flow L183](flow.tex#L183), [flow L190](flow.tex#L190) |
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
| [`Scan.lists`](../DFVS/ReachScan.lean#L347-L348) | [main L182](main.tex#L182) |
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
| [`SCC.adj`](../DFVS/SCC.lean#L55) (private) | [main L182](main.tex#L182) |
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
| [`tower`](../DFVS/Hierarchy.lean#L19-L21) | [main L111](main.tex#L111) |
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
| [`logStar`](../DFVS/Hierarchy.lean#L60) | [main L111](main.tex#L111) |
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
| [`Compression.Run`](../DFVS/Compression.lean#L86-L88) | [main L117](main.tex#L117) |
| [`Compression.Run.casesOn`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.noConfusion`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.rec`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.recOn`](../DFVS/Compression.lean#L86-L88) | §8 |
| [`Compression.Run.out`](../DFVS/Compression.lean#L87) | §8 |
| [`Compression.Run.work`](../DFVS/Compression.lean#L88) | §8 |
| [`Compression.Solver`](../DFVS/Compression.lean#L90) | §8 |
| [`Compression.DisjointCorrect`](../DFVS/Compression.lean#L93-L96) | §8 |
| [`Compression.Correct`](../DFVS/Compression.lean#L98-L100) | §8 |
| [`Compression.Minimum`](../DFVS/Compression.lean#L102-L103) | [main L117](main.tex#L117) |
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
| [`Recursive.regionPlan`](../DFVS/Blocks.lean#L149-L159) | §9 |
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

### [Pivot](../DFVS/Pivot.lean)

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
| [`Recursive.scan_spec`](../DFVS/Select.lean#L188-L206) · [statement](../DFVS/Select.lean#L188-L192) · [proof](../DFVS/Select.lean#L193-L206) | [recursive L202](recursive.tex#L202) |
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
| [`dfvs`](../DFVS/Main.lean#L20-L21) | [guide L65](guide.tex#L65), [guide L103](guide.tex#L103), [main L127](main.tex#L127), [ram L65](ram.tex#L65), [ram L219](ram.tex#L219), [ram L223](ram.tex#L223), [ram L256](ram.tex#L256), [ram L273](ram.tex#L273) |
| [`proposition9`](../DFVS/Main.lean#L25-L37) · [statement](../DFVS/Main.lean#L25-L31) · [proof](../DFVS/Main.lean#L32-L37) | [algorithm L436](algorithm.tex#L436), [algorithm L446](algorithm.tex#L446), [guide L36](guide.tex#L36) |
| [`theorem1_explicit`](../DFVS/Main.lean#L40-L44) · [statement](../DFVS/Main.lean#L40-L42) · [proof](../DFVS/Main.lean#L43-L44) | [guide L18](guide.tex#L18), [main L143](main.tex#L143), [main L148](main.tex#L148) |
| [`theorem1`](../DFVS/Main.lean#L47-L51) · [statement](../DFVS/Main.lean#L47-L49) · [proof](../DFVS/Main.lean#L50-L51) | [guide L18](guide.tex#L18), [main L143](main.tex#L143), [main L148](main.tex#L148) |
| [`theorem2`](../DFVS/Main.lean#L55-L60) · [statement](../DFVS/Main.lean#L55-L57) · [proof](../DFVS/Main.lean#L58-L60) | [compression L379](compression.tex#L379), [guide L20](guide.tex#L20), [main L126](main.tex#L126), [main L135](main.tex#L135) |
| [`no_answer_iff`](../DFVS/Main.lean#L62-L68) · [statement](../DFVS/Main.lean#L62-L63) · [proof](../DFVS/Main.lean#L64-L68) | [guide L20](guide.tex#L20), [main L126](main.tex#L126), [main L135](main.tex#L135) |
| [`multigraph`](../DFVS/Main.lean#L71-L84) · [statement](../DFVS/Main.lean#L71-L74) · [proof](../DFVS/Main.lean#L75-L84) | [compression L292](compression.tex#L292), [compression L319](compression.tex#L319), [guide L20](guide.tex#L20) |
| [`dfas`](../DFVS/Main.lean#L87-L89) | [compression L378](compression.tex#L378), [guide L66](guide.tex#L66), [main L155](main.tex#L155) |
| [`corollary10`](../DFVS/Main.lean#L91-L116) · [statement](../DFVS/Main.lean#L91-L95) · [proof](../DFVS/Main.lean#L96-L116) | [compression L325](compression.tex#L325), [compression L338](compression.tex#L338), [guide L38](guide.tex#L38), [main L154](main.tex#L154), [main L161](main.tex#L161) |
| [`corollary10_coarse`](../DFVS/Main.lean#L118-L122) · [statement](../DFVS/Main.lean#L118-L119) · [proof](../DFVS/Main.lean#L120-L122) | [guide L38](guide.tex#L38), [main L154](main.tex#L154), [main L161](main.tex#L161) |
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
