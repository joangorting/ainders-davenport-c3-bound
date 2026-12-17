# A Uniform Upper Bound $C_{53} \le 231/71$ for the Rank-Three Davenport Constant and Sub-$13/4$ Bounds Away from $n = 143$ — Verification Package (`v1.0.0`)

- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen, Denmark)
- **Version:** `v1.0.0` (17 December 2026)
- **Zenodo DOI:** `https://doi.org/10.5281/zenodo.25334452`
- **GitHub Repository:** `https://github.com/joangorting/ainders-davenport-c3-bound`
- **Target Constant:** Tao `teorth/optimizationproblems` Constant `53a` ($C_{53} := \sup_{n \ge 2} (\mathsf{D}(C_n^3) - 1)/(n - 1)$)
- **Status:** Preprint (`v1.0.0`). Two independent AI-assisted technical audits were conducted prior to release. The manuscript has not undergone independent human peer review.

## Headline Results

The two core short zero-sum theorems ($\mathsf{s}_{\le 14}(C_{11}^3) \le 142$ and $\eta(C_7^3) \le 94$) are proved without December 2026 preprint inputs. The multi-zero-sum ladders and global bounds below rely on the unrefereed December 2026 preprint bounds `(I1)–(I4)` (Eriksson, Wright) and the additional estimate for $p=13$ (Eriksson, Proposition 4.2) listed in Section 2 of `main.pdf`.

1. **Proposed Uniform Upper Bound (all $n \ge 2$):**
   $$C_{53} \;\le\; \frac{231}{71} \;\approx\; 3.25352113^*,$$
   strictly improving the benchmark entry $463/142 \approx 3.26056338^*$ (`NW2026-53a`, 16 Dec 2026) by $1/142$, with $\mathsf{D}(C_{143}^3) \le 463$ (via Two-Stage Reserve-and-Absorb $\mathsf{s}_{\le 14}(C_{11}^3) \le 142$, combined with `(I1)` to obtain $A(11) = 56, c(11) = 36$, plus an explicit $p = 17$ ladder $c(17) = 62$ shifting the universal tail to $Q \ge 19$).
2. **Sub-$13/4$ Clearance Away from $n = 143$:**
   The import-free local bound $\eta(C_7^3) \le 94$, combined with `(I3)` ($\mathsf{s}_{\le 8}(C_7^3) \le 87$) and `(I4)` ($\mathsf{s}_{\le 9}(C_7^3) \le 79$), gives $A(7) = 30, c(7) = 18$, proving
   $$\forall n \ge 2,\quad n \neq 143 \;\implies\; \frac{\mathsf{D}(C_n^3) - 1}{n - 1} \;\le\; \frac{123}{38} \;\approx\; 3.23684211^* \;<\; \frac{13}{4} = 3.25,$$
   with $\mathsf{D}(C_{77}^3) \le 247$ and $\mathsf{D}(C_{1001}^3) \le 3235$. Either relaxing $\eta(C_7^3) \le 94$ to $97$ or relaxing the bound on $\mathsf{s}_{\le 8}(C_7^3)$ from $87$ to $88$ preserves $C_{53} \le 231/71$ when applied separately. The ladder does not give that global estimate if both are relaxed. The strict sub-$13/4$ argument uses both stronger bounds.

## Archive Contents

- `main.pdf` (deterministic Tectonic 0.17.0, `SOURCE_DATE_EPOCH=1797379200`, `TZ=UTC`, 0 diagnostics)
- `main.tex`, `references.bib` (23 bibliography entries, 0 missing, 0 uncited)
- `certify_53a_world_record.py` (stdlib-only AST-pure `(0, 0, 0)` zero-float verifier—also auditing `ast.Div` and rejecting `python -O`/`-OO`—covering Lemmas A–B, exhaustive $Q^-(3, 3)$ across all $59{,}046$ coprime forms, Two-Stage Reserve-and-Absorb at $p = 11$, full 3-orbit $\eta(C_7^3) \le 94$ verification with $48$-term regression witness, all local prime ladders $p \in \{2, 3, 5, 7, 11, 13, 17\}$, $Q \ge 19$ tail, all $479$ divisors of $12{,}252{,}240$ via DP and Smith's rule including top-5/rank-9 ordering assertions, Lean/BibTeX consistency, and deterministic Tectonic `--build` / `--cross-platform` checks)
- `lean_bundle/` (standalone pure-`Init` Lean 4.34.1 library `DavenportC53Record`, 0 Mathlib, 3 content modules, 33 theorems, 20 audited headline declarations in `AuditAxioms.lean`, 0 `sorryAx`, 0 `native_decide`, standard Lean 4 axioms only, verified via `lake --wfail build` and `lake env leanchecker -v --fresh DavenportC53Record`)
- `README.md`, `LICENSE` (MIT for code/Lean; CC BY 4.0 for manuscript/tables), `SHA256SUMS.txt`

## Verification Boundary

See Table 6 of `main.pdf` for the full scope matrix:
- **Lean 4.34.1 kernel (`lean_bundle/`):** Freeze–Schmid ladders (`p = 7, 11, 17`), linear stabilization, excess peeling, prime-power dichotomy ($Q \ge 19$ vs $479$ divisors of $12{,}252{,}240$), `global_C53_le_231_71`, all $65$ canonical elliptic $12$-conics, all $330$ $7$-subsets of $\mathbb{F}_{11}$, all $9$ two-direction witnesses, Frobenius $Q^-(3, 11)$ exponents, Lucas $e_{11}$, and the Two-Stage Reserve-and-Absorb budget inequalities ($\le 142$, remainders $> 111$ and $> 36$). **Crucial scope boundary:** `D`, `Dk`, and `sLe` are uninterpreted abstract predicates inside `GroupBounds` (which assumes monotonicity, Olson's theorem, the inductive method, and Freeze–Schmid as structure fields); standalone helper definitions `Vec3`/`sum3` in `Defs.lean` are not wired to `GroupBounds`, and no concrete sequence model over $(\mathbb{Z}/n\mathbb{Z})^3$ is instantiated in Lean. The ladders for $p \in \{7, 11, 17\}$ are separate implications (primes $p \in \{2, 3, 5, 13\}$ have no Lean ladders), and `global_C53_le_231_71` takes the universal prime bound and all seven local linear bounds directly as hypotheses.
- **AST-pure exact Python (`certify_53a_world_record.py`):** Exact integer/rational finite checks, including the $1{,}041$ other normalized quadric parameter cases in $\mathbb{F}_{11}^3$, exhaustive $Q^-(3, 3)$ sanity check, complete $\eta(C_7^3) \le 94$ search ($f(7, 1..5)$, 2D mult-$6$ structure, $S_3$-action on coefficient pairs, and $3$-orbit $9$-core elimination), all seven local prime ladders ($p \in \{2, 3, 5, 7, 11, 13, 17\}$), and exact ranking across all $479$ divisors of $12{,}252{,}240$.
- **Paper proofs (`main.pdf`, Sections 2–5):** Group-ring realization of Two-Stage Reserve-and-Absorb, elementary 3-class Coprime Quadric Intersection Dichotomy (incl. Frobenius bijection on $Q^-(3, p)$), $\mathbb{P}^2(\mathbb{F}_7)$ $9$-arc parity, plus peer-reviewed base theorems and unrefereed December 2026 preprint inputs `(I1)–(I4)` explicitly itemized in Section 2.

## Quick Replay Commands

```bash
# 1. Verify file integrity
shasum -a 256 -c SHA256SUMS.txt

# 2. Run AST-pure zero-float mathematical + PDF double-build + text-match verification (~18s)
python3 -I -S -B certify_53a_world_record.py --build --cross-platform

# 3. Replay standalone pure-Init Lean 4.34.1 package (~11s build + ~35s fresh kernel replay)
cd lean_bundle
lake --wfail build
lake env leanchecker -v --fresh DavenportC53Record
lake env lean AuditAxioms.lean
```

## AI-Assistance Disclosure

AI systems (OpenAI GPT-5.4 / Codex, Claude Fable 5.2, and Astra Pro) substantially assisted with proof exploration, finite exact integer searches, Lean 4 formalization, Python verification scripting, two independent blind pre-release technical audits, citation auditing, and manuscript drafting. Anders Houlberg designed and directed the research workflow and bears full responsibility for all mathematical claims, citations, formalization scope disclosures, and final text. This work has not yet been peer-reviewed by independent human researchers.
