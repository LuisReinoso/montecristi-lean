# Rules as code and formal legal verification: landscape as of December 2026

Research date: 2026-12-12. GitHub figures (stars, dates) come from the GitHub search API on that date. Facts from my background knowledge that I could not confirm this session are marked "(unverified)".

## OpenFisca: country models, governance, Latin America

### Takeaway
OpenFisca is an AGPL Python engine for tax-benefit microsimulation. Its active models are France, with several extensions, plus Tunisia, Senegal, French Polynesia and Paraguay. A Paraguay package in the official org is its only confirmed Latin American model, and it shows little activity. I found no OpenFisca package for Mexico, Uruguay, Colombia, Chile or Ecuador. The New Zealand and Canadian government repos have gone quiet.

### Cited Findings
- OpenFisca's engine is "independent of the country", so any country can be simulated. It is written in Python and licensed AGPL — [Interoperable Europe / Joinup](https://interoperable-europe.ec.europa.eu/collection/justice-law-and-security/solution/openfisca)
- OpenFisca won Joinup's Most Innovative Open-Source Software Award in 2019 and the World Government Summit Edge of Government Innovation Award in 2023. The showcase lists Barcelona (*Les meves ajudes*, a benefits eligibility tool), France (*LexImpact*, the Assemblée nationale's reform simulator) and Japan (a benefits estimator from the Institute for Poverty Prevention). The homepage names an "Association" but gives no governance or funding details — [openfisca.org](https://openfisca.org/en/)
- GitHub repos and last-push dates on 2026-12-12:
  - openfisca-france: 322 stars, pushed 2026-12-10. Extensions also active in 2026: france-data, indirect-taxation, local, entreprises (firm taxation), pension and inheritance.
  - openfisca-tunisia: pushed 2026-12-01. openfisca-senegal: pushed 2026-12-09. govpf/openfisca-pf (French Polynesia): pushed 2026-11-06.
  - openfisca/openfisca-paraguay: 1 star, pushed 2026-02-10.
  - BetterRules/openfisca-aotearoa (New Zealand): pushed 2025-03-13. digitalaotearoa/openfisca-aotearoa: pushed 2025-05-05.
  - DTS-STN/openfisca-canada-dts (Canada, ESDC digital team): pushed 2021-06-16.
  - project-inclusive/OpenFisca-Japan-MCP: pushed 2026-04.
  - Source: [GitHub search API, query "openfisca in:name"](https://github.com/search?q=openfisca+in%3Aname&type=repositories)
- PyPI publishes `openfisca-paraguay` 0.2.1 — [PyPI](https://pypi.org/project/openfisca-paraguay/)
- The IDB lists OpenFisca in its open-source code catalog (code.iadb.org), and its knowledge page carries a "Country - Uruguay" tag. The snippet does not say whether a Uruguay model exists — [IDB Knowledge](https://knowledge.iadb.org/en/code-development/open-source-solutions/openfisca); [IDB Code](https://code.iadb.org/en/tools/openfisca)
- Latin American tax-benefit microsimulation runs mostly on non-OpenFisca platforms, for example LATINMOD for Uruguay and MEXMOD for Mexico, both EUROMOD-family models — [Microsimulation.ac.uk, Uruguay (LATINMOD)](https://www.microsimulation.ac.uk/?p=6116); [EUROMOD models A-Z](https://www.microsimulation.ac.uk/euromod/models/)
- Searches for openfisca-uruguay, -mexico, -colombia and -chile repos found nothing — [GitHub search, same query]

### Inferences
- In Latin America, OpenFisca is close to absent: one sparse Paraguay package. Ecuador has no OpenFisca model, so the microsimulation layer the user plans would face no competition from it.
- OpenFisca parameters use YAML with dated values and optional `reference` fields (legislation URLs). Those dates give point-in-time parameters, but nothing ties a value to a verbatim text quote or a gazette edition (unverified this session; based on knowledge of the parameter format).
- OpenFisca computes. It does not prove properties.

### Gaps
- I could not confirm OpenFisca Association governance (members, board, funders) from a primary page this session.
- An "OpenFisca Mexico" was rumoured; GitHub shows nothing. A private or government-internal deployment in Uruguay or Mexico cannot be ruled out.

## PolicyEngine

### Takeaway
PolicyEngine is a nonprofit microsimulation platform. Its engine, policyengine-core, is forked from OpenFisca-Core, and it ships US and UK models with an early-stage Canada model. Its parameters inherit OpenFisca's dated-value and legislation-reference design. It computes household and population impacts but does not prove properties or quote verbatim text with gazette editions.

### Cited Findings
- Country models: policyengine-us, policyengine-uk and policyengine-canada (labelled "EARLY") — [PolicyEngine GitHub](https://www.github.com/PolicyEngine)
- PolicyEngine/policyengine-core is "Core microsimulation engine for PolicyEngine models. Forked from OpenFisca-Core." It was pushed 2026-12-12. policyengine-canada was pushed 2026-11-30 — [GitHub search API](https://github.com/PolicyEngine/policyengine-core)
- Its documentation describes "parameters" as policy settings such as personal allowances and benefit rates, and publishes a US parameters reference — [policyengine.py docs: core concepts](https://policyengine.github.io/policyengine.py/core-concepts); [US parameters](https://policyengine.github.io/policyengine.py/reference/parameters_us.html)
- The Digital Government Hub (Beeck Center) profiles PolicyEngine as "Digitizing Policy + Rules as Code", saying it starts from legislation to model eligibility and taxes — [Digital Government Hub](https://digitalgovernmenthub.org/publications/policyengine/)
- The policyengine-us README names End Poverty Make Trillions among its grant funders. I found no complete funding list — [PyPI policyengine-us](https://pypi.org/project/policyengine-us/0.260.0/)
- Downstream reuse: `than4213/lawlib`, a Lean 4 library, formalizes the US EITC. Per a search snippet, some of its generated content comes from policyengine-us (AGPL-3.0), and one module proves where statutory arithmetic differs from administered rounding — [GitHub lawlib, via search snippet](https://github.com/than4213/lawlib). The repo returned 404 when fetched, so this is unconfirmed.

### Inferences
- PolicyEngine has point-in-time versioning through dated parameter values (OpenFisca heritage), and parameters often carry statute or regulation reference URLs (unverified this session). It does not do verbatim-quote checking, gazette-edition linkage or proofs.
- I found no Latin American PolicyEngine model.

### Gaps
- The about page did not return content. Total funding, staff size and whether other countries (for example Nigeria or Israel) remain in active use are unconfirmed.

## Catala, Blawx, L4/Legalese, LexiFi, DMN

### Takeaway
Catala (Inria) is the strongest "faithful-by-construction" language. Its literate programming places code next to each legal article, it implements Lawsky's default logic, and its compiler is partly certified. Its flagship case is the French housing benefits (CNAF). Blawx (s(CASP), Jason Morris) and L4 (Legalese, Singapore) target rules logic and explanations, not microsimulation.

### Cited Findings
- Catala is "a domain-specific language for deriving faithful-by-construction algorithms from legislative texts". It annotates the legal text article by article, has first-class default logic based on Sarah Lawsky's "A Logic for Statutes", a partly formalized and certified compiler, and VSCode/LSP tooling. The README warns that the compiler "is yet unstable". The repo has about 2.5k stars and 5.9k commits, and describes Catala as "a research project from Inria" — [CatalaLang/catala](https://github.com/CatalaLang/catala)
- The housing-benefits (aides au logement) implementation is in the Catala examples. The CNAF production calculation runs on its own CRISTAL/Oracle system. A Merigoux presentation estimates the Catala reimplementation took about 1.5 to 2 person-months — [Merigoux, SIF 2022](https://archive.societe-informatique-de-france.fr/wp-content/uploads/2022/10/Denis-Merigoux.pdf); [Catala aides_logement PDF, Zenodo 2022](https://zenodo.org/records/7357625/files/aides_logement.pdf)
- Searches for DGFiP adoption of Catala in 2025 and 2026 found nothing. DGFiP's 2025 activity report and AI communications do not mention Catala in the results I saw — [DGFiP 2025 report](https://www.impots.gouv.fr/actualite/publication-du-rapport-dactivite-2025-de-la-dgfip); [leto.legal](https://www.leto.legal/news/dgfip-impots-ia-strategie-2025-souverainete-2026)
- Blawx is an open-source web interface to s(CASP) built on Blockly, with defeasible reasoning, by Jason Morris (former Alberta lawyer, previously at SMU's Centre for Computational Law). The 2020 OECD primer featured it — [Morris blog](https://gauntlet173.github.io/post/page/2); [CIAJ demo, 2020](https://ciaj-icaj.ca/wp-content/uploads/documents/2020/11/ld244_blawx-rules-as-code-demonstration_jason-morris.pdf?id=12708)
- Morris later worked in the Canadian federal government "on encodings of legislation to ensure legal software quality" — [Lean Zulip, "Lean4 for Law"](https://leanprover-community.github.io/archive/stream/113489-new-members/topic/Lean4.20for.20Law.html)
- Legalese (Singapore) develops L4. Its tooling compiles L4 into apps, decision services and natural-language explanations, and its VS Code extension 1.6 deploys "AI skills and MCP tools to Legalese Cloud". Legalese reports acquiring Monad Solutions — [legalese.com](https://legalese.com/); [legalese.com/about](https://legalese.com/about)

### Inferences
- Catala is the closest analogue to "rule tied to legal text". It interleaves article text with code, but the text is not mechanically compared against an official edition, and gazette edition is not a first-class attribute (unverified beyond the README). Catala proves compiler correctness and supports testing; it does not prove domain properties such as monotonicity in user code.
- None of these tools has a Spanish-language or Latin American deployment that I could find.

### Gaps
- LexiFi (a commercial OCaml contract-description company, unverified) and DMN-based efforts (Camunda; Dutch government use, unverified) came up in no search this session.
- I could not confirm DGFiP use of Catala, or the M-language/Mlang income tax work, from 2025-2026 sources.

## Lean, Coq and Isabelle formalizations of law (2022 to Dec 2026), including the December 2026 wave

### Takeaway
In the week of 5 to 12 December 2026 there was an explosion of "law in Lean 4" repositories. Most follow Lexifina's `lean-us-law` template: provisions as structural data, with kernel-checked cross-reference and in-force proofs. They cover the US, Canada, Brazil, Mexico, Colombia, Chile, Argentina, Venezuela, Peru, Spain, Portugal, China, the Netherlands and others. Two other Ecuador constitution repos already exist, one of them the user's own. The wave is mainly structural linting; few repos prove substantive numeric properties.

### Cited Findings
- **Lexifina lean-us-law** (356 stars; created 2026-12-05):
  - US Constitution, US Code (~757,554 provisions), CFR (~2.1M) and 27 states, 3,235,128 provisions in total.
  - A kernel-checked theorem shows every reference names an existing provision in force; repealed provisions are kept only so references to them can be shown to fail.
  - Dated snapshots: USC through Public Law 119-149, eCFR to 3 Dec 2026. A sources table gives edition and publisher.
  - A rules layer of typed `Norm` values (duty, prohibition, permission, power, penalty and others) quotes its words exactly.
  - Lean 4.35, core only (no Mathlib). License CC0. Part of `lexifina/global-law`.
  - Source: [lexifina/lean-us-law](https://github.com/lexifina/lean-us-law)
- Lexifina's own repos include lean-brazil-law and lean-romania-law, both created 2026-12-06 — [GitHub search API](https://github.com/lexifina)
- Press coverage reports about 65,000 flagged inconsistencies, more than 26,000 proven by Lean, in five categories. Broken references are the most common. The article warns that flagged references may not matter in practice. Its 10 Dec correction says follow-on projects were Romania and Brazil, not Quebec and Czechia — [hashout.jp, 9-10 Dec 2026](https://hashout.jp/ai/15541/)
- **richardsondx/lean-canadian-law** (273 stars; created 2026-12-08):
  - 973 Acts and 4,901 regulations per language, in English and French, plus the Constitution Acts.
  - Kernel-proved faults: 101 internal cross-reference faults, 132 dangling external references, 5,631 undefined-term references. Some other checks are executable only.
  - It does not check EN/FR semantic equivalence. Its rules layer is a pilot: 63 rules plus a 42-rule Canada Workers Benefit regime.
  - Lean 4.23.0. Credits Lexifina's method. Built from the Justice Canada XML snapshot of 8 Dec 2026.
  - Provincial siblings (Ontario, Alberta and BC marked done; Yukon, Nunavut, New Brunswick and NWT repos created 2026-12-11).
  - Source: [GitHub](https://github.com/richardsondx/lean-canadian-law)
- Other Lean 4 law repos created December 2026, each listed with its GitHub description:
  - degrootruben/lean-dutch-law (120 stars): 581k cross-references, 1,079 dangling.
  - lean-cn-law/lean-cn-law (113 stars): PRC.
  - microchipgnu/portugalean (54 stars): Portuguese Constitution and eight codes.
  - tomzorz/lean-hu-law (Hungary), tajo48/lean-pl-konstytucja (Poland), haraldschilly/austrian-law-lean (Austria), ValentinStrach/eu-law-lean (EU), UALNT/lean-danish-law (Denmark), l0cka/lean-aus-law (Australia).
  - nlaanait/us-tax-lean (IRC §351 / Title 26, extracted from lexifina/global-law).
  - Source: [GitHub search API, 2026-12-12](https://github.com/search?q=lean+law&type=repositories)
- **Latin America and Spanish-language Lean repos** (GitHub descriptions, Dec 2026 unless noted):
  - **Brazil:**
    - renoirvieir4/lean-brazilian-civil-code (99 stars): 44 faults, plus a lint of reform bill PL 4/2025.
    - renoirvieir4/lean-brazilian-criminal-code: 77 faults, "penalties read by the kernel".
    - renoirvieir4/lean-brazilian-federal-constitution: 1988 Constitution plus all 148 amendments, 122 faults.
    - gdavidss/direito-em-lean: "103 kernel-certified drafting faults and the 2026 income tax reform proved for every input".
    - caarlos0/mcr-law-lean: municipal laws of Marechal Cândido Rondon, PR.
  - **Mexico:**
    - CoyStan/lean-mexican-law (89 stars): structure and citations, work in progress.
    - fiscalisto/leyes-mexico-lean: "122 leyes fiscales y laborales vigentes… 91 teoremas, 0 sorry".
  - **Colombia:** cgarciae/lean-colombian-law: "structure, extracted citations, and formal statutory proofs".
  - **Chile:** elcomparemaquito/ley-chilena-lean. Separately, maria-rcks/chiLEAN (Constitution 1980–2026) is cited as the model in the venLEAN README.
  - **Argentina:**
    - augusto-rehfeldt/ar-law-proofs: national tax law, created 2026-11-24.
    - ezeql/constitucion-argentina-lean: "texto oficial InfoLEG byte a byte, historia 1853–1995".
    - azha2005/leanacional: "cada cita comprobada byte a byte".
  - **Peru:** crafter-research/leyes-pe (SPIJ plus Congreso SPLey).
  - **Spain:** PabloPC05/lean-ley-espanola, alektebel/boe2lean (BOE to Lean), mejiasd3v/spanish-law-lean.
  - **Venezuela:** nochinxx/venLEAN.
  - **Ecuador:**
    - dsanchezp18/leyes-ecuador-lean (this project; 6 stars, created 2026-12-10).
    - kaijin7/constitution-ec (Python and Lean, created 2026-12-10).
  - Source: [GitHub search API, 2026-12-12](https://github.com/search?q=lean+ley&type=repositories)
- **nochinxx/venLEAN:**
  - Venezuela's 1999 Constitution plus its amendment chain. The README says each step cites the Gaceta Oficial.
  - The current Art. 230 is derived by applying the 2009 amendment, not asserted. The rejected 2007 reform is recorded as a "no-edición".
  - Compares two official 2009 reproductions (COTEJO.md).
  - Findings are tagged Lean (kernel-verified), Lectura (human reading) or Ensayo (opinion). The README states that Lean never checks that an encoding is faithful to the article.
  - Lean 4.36.0, no Mathlib.
  - Source: [GitHub](https://github.com/nochinxx/venLEAN)
- **kaijin7/constitution-ec** (Ecuador):
  - An "experimental" study of the Ecuadorian Constitution.
  - Three studies: the 2014–2018 amendment history (17 proposals and 15 amendments versus approval thresholds), seat conservation under rounding against 221 documented allocations, and subdivision identity across editions.
  - 17 detector families, 289 audited Lean theorems, 126 tests, 45 SHA-256-verified PDF sources. "0 constitutional errors certified." No Mathlib.
  - Does not redistribute the PDFs. No general license. 31 commits, 0 stars. Research cutoff 10 Dec 2026.
  - The README does not say whether it cites Registro Oficial editions (possibly in SOURCES.md, not read).
  - Source: [GitHub](https://github.com/kaijin7/constitution-ec)
- Earlier Lean work:
  - Chris Bailey's ProLaLa 2022 talk encoded a tax statute and its forms in Lean 4 and proved the delegated rules consistent with it — [Morris blog](https://gauntlet173.github.io/post/debugging_tax_forms_with_formal_verification)
  - Microsoft Research talk "Correct computational law and civil procedure with the Lean Proof Assistant" — [Microsoft Research](https://microsoft.com/en-us/research/?p=888393)
  - A Lean Zulip thread notes that verification of this kind "is usually done using Rocq, but it is slowly changing" — [Zulip "Legal and Lean"](https://leanprover-community.github.io/archive/stream/236449-Program-verification/topic/Legal.20and.20Lean.html)
- Academic work in 2026:
  - "Law and Order: Tax Law Autoformalization" (arXiv 2610.02792): an LLM neuro-symbolic system produces more than 10k lines of Lean from tax forms; the authors report 100% accuracy versus 66% for the best LLM. These are the authors' own claims — [arXiv](https://arxiv.org/pdf/2610.02792)
  - "Closing the Loop: Formally Verified Law as a Reward Signal for Self-Improving Legal AI" — [arXiv 2606.23913](https://arxiv.org/pdf/2606.23913)

### Inferences
- The user's distinctive "structural plus cross-reference in Lean, no Mathlib" layer is now commoditised: dozens of copies exist, including two for Ecuador and several for Spanish-speaking countries.
- What remains rare across the wave:
  - (a) Byte-for-byte verbatim quotation tied to a specific official edition. Only ezeql/azha2005 (InfoLEG), venLEAN (Gaceta Oficial) and lean-us-law (quotes plus edition table) claim it.
  - (b) A gazette-edition amendment chain giving point-in-time versions. venLEAN is the closest analogue; lean-us-law uses snapshots instead.
  - (c) Substantive numeric theorems (bounds, monotonicity, conformity of a statute with a constitutional rule). Only a few claim them: direito-em-lean's tax reform "for every input", fiscalisto's 91 theorems, ar-law-proofs, lawlib's EITC rounding.
  - (d) Linkage of the proved rules to a household or firm microsimulation. I found nothing doing this.
- Most wave repos are days old, with no independent legal review. Their fault counts (for example 65k for the US) are self-reported and largely about references.
- Lawsky's formalization influence is via default logic in Catala (cited in the Catala README). I did not retrieve her recent tax-formalization papers.

### Gaps
- I did not read the READMEs for lean-colombian-law, leyes-mexico-lean, ley-chilena-lean, chiLEAN or ar-law-proofs, so their depth is known only from one-line descriptions.
- I did not open lexifina/global-law to see whether Ecuador is in its corpus. If it is, that is a direct overlap on raw text.
- Coq/Rocq and Isabelle law projects beyond Catala's certified compiler were not surveyed.
- Sarah Lawsky's 2024-2026 publications were not retrieved.

## Government Rules as Code programs (NZ, NSW, Canada, OECD OPSI, US, France)

### Takeaway
The OECD OPSI 2020 "Cracking the Code" primer remains the reference framing. The government code I could see is stale: NZ OpenFisca-Aotearoa was last pushed in 2025, Canada's OpenFisca-DTS in 2021. Active government use is concentrated in France (OpenFisca-France, LexImpact).

### Cited Findings
- OECD OPSI working paper "Cracking the Code: Rulemaking for humans and machines" (2020) proposes that governments create an official machine-consumable version of laws and regulations — [OECD OPSI rac-wp PDF](https://oecd-opsi.org/wp-content/uploads/2022/03/rac-wp.pdf)
- NZ: BetterRules/openfisca-aotearoa, "Aotearoa New Zealand legislation as code", last pushed 2025-03-13; the digitalaotearoa fork was last pushed 2025-05-05 — [GitHub](https://github.com/BetterRules/openfisca-aotearoa)
- Canada: DTS-STN/openfisca-canada-dts (ESDC) was last pushed 2021-06-16. A Canadian federal employee (Jason Morris) described ongoing legislation-encoding work for legal software quality on the Lean Zulip — [GitHub](https://github.com/DTS-STN/openfisca-canada-dts); [Zulip](https://leanprover-community.github.io/archive/stream/113489-new-members/topic/Lean4.20for.20Law.html)
- US: the Digital Government Hub (Beeck Center / Digital Benefits Network) hosts a Rules as Code publication series, including PolicyEngine and Jason Morris author pages — [Digital Government Hub](https://digitalgovernmenthub.org/publications/policyengine/); [Morris author page](https://digitalgovernmenthub.org/authors/jason-morris/)
- France: LexImpact (Assemblée nationale) runs on OpenFisca — [openfisca.org](https://openfisca.org/en/)

### Inferences
- These programs centre on eligibility and benefit calculators and on OpenFisca or DMN-style engines. None I found proves properties or ties rules to gazette editions.

### Gaps
- I retrieved no primary 2025-2026 sources on NSW (Policy Lab / RaC), the Beeck Center community's current state, Mes Aides / 1jeune1solution, or the OPSI 2023+ updates. Their status as of late 2026 is unverified.

## Rules as code in Ecuador and Latin America

### Takeaway
Before December 2026, Latin American rules-as-code activity was thin: a Chile trade-rules pilot with Xalgorithms, a Uruguayan academic article, an inactive OpenFisca Paraguay package, and EUROMOD-family microsimulation (LATINMOD, MEXMOD). Since 5 Dec 2026 there have been many Spanish- and Portuguese-language Lean repos (listed above), including a second Ecuador constitution project. No government program in the region was found.

### Cited Findings
- Chile's Ministry of Foreign Affairs ran a pilot with the Xalgorithms Foundation for an open repository of trade rules in digitally executable form, aiming to be the first jurisdiction to publish trade rules as standardized data packages — [OECD OPSI](https://oecd-opsi.org/?p=25521) (date not shown in snippet)
- Uruguay: Marcelo Bauzá Reilly (Universidad de la República) published a 2023 article on the rules-as-code movement and pandemic-era experience — [search snippet via revistas](https://revistas.udec.cl/index.php/gyap/article/download/22340/19963/61917) (attribution to this URL uncertain)
- The IDB has published "AI for Better Regulation" for LAC, which covers adjacent topics — [IDB](https://publications.iadb.org/publications/english/document/Artificial-Intelligence-for-Better-Regulation-Opportunities-and-Challenges-for-Latin-America-and-the-Caribbean.pdf)
- Ecuador: kaijin7/constitution-ec and this project (dsanchezp18/leyes-ecuador-lean), both created 2026-12-10 — [GitHub](https://github.com/kaijin7/constitution-ec)

### Inferences
- No Ecuadorian repo found covers the Código del Trabajo or links proved rules to microsimulation. kaijin7 focuses on constitutional amendments, electoral seat rounding and edition identity; the user's project could cite it and differentiate from it.

### Gaps
- I found no Ecuadorian government (MINTEL, SRI, MDT) rules-as-code initiative. Absence of evidence is not conclusive.
- The Uruguay article's exact venue was not confirmed.

## Which link verbatim text plus gazette edition with point-in-time versions, and which prove properties

### Takeaway
No single project combines all four of the user's features: verbatim text, gazette edition per rule, point-in-time versions, and proved substantive properties feeding microsimulation. Microsimulators (OpenFisca, PolicyEngine) have dated parameters but no proofs. Catala has text interleaving but no gazette linkage. The Lean wave has proofs, mostly structural. venLEAN and the InfoLEG byte-for-byte Argentine repos are the nearest on text and gazette.

### Cited Findings (summary matrix; sources as above)
| Project | Verbatim text | Gazette edition | Point-in-time | Proves properties | Microsim |
|---|---|---|---|---|---|
| OpenFisca / PolicyEngine | No (reference URLs) | No | Yes (dated params) | No | Yes |
| Catala | Interleaved article text | Not first-class | Some date handling (unverified) | Compiler certified; tests | Partial (benefit calculators) |
| lexifina/lean-us-law | Quotes exact words | Edition/publisher table | Snapshot | Structural (refs, in force) | No |
| lean-canadian-law | Unclear | XML snapshot dated | Snapshot | Structural; small rules pilot | No |
| venLEAN (VE) | Compared across official editions | Gaceta Oficial per step | Amendment chain | Structural plus derivation | No |
| constitucion-argentina-lean, leanacional | Byte for byte (InfoLEG) | InfoLEG | 1853–1995 history | Structural | No |
| direito-em-lean (BR), leyes-mexico-lean, ar-law-proofs | Unknown | Unknown | Unknown | Numeric theorems claimed | No |
| kaijin7/constitution-ec (EC) | Short fragments; SHA-256 sources | Not stated | Edition comparison | 289 theorems (amendments, rounding) | No |
| leyes-ecuador-lean (this project) | Verbatim vs Lexis, script-checked | Registro Oficial per reform | Per edition | decide/omega theorems | Planned |

### Inferences
- The remaining gap is the combination plus the scope: an Ecuadorian corpus (Constitution and Código del Trabajo) where each rule is (1) quoted verbatim and machine-checked against the current text, (2) pinned to its Registro Oficial edition, (3) proved (bounds, monotonicity, conformity of the Código del Trabajo with constitutional rules), and (4) exported as dated parameters to an OpenFisca/PolicyEngine-style household and firm microsimulation. No Ecuador OpenFisca model exists to compete with step 4.
- Reusing OpenFisca-Core or policyengine-core as the microsimulation layer, with parameters generated from the Lean modules, would be the shortest path to interoperability.

### Gaps
- The depth of the newest LatAm Lean repos (Mexico, Colombia, Brazil tax) is unverified beyond their GitHub descriptions. Some may already prove numeric properties of labor law, so they need a closer read before any claim of novelty.
