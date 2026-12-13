# Visibly Pushdown Languages in Groups — Machine-Checked Resolution of Ciobanu–Turaev (2026) Conjecture 1

A Palomar-Registry-compliant Lean 4.36.0 / Mathlib repository containing a
universal, self-contained, machine-checked proof of **Conjecture 1** of
Laura Ciobanu and Daniel Turaev,
[*Visibly Pushdown Languages in Groups*](https://arxiv.org/abs/2604.22375v1)
(`arXiv:2604.22375v1`, accepted to DLT 2026), together with **Theorem 2** and
**Theorem 1** as immediate corollaries.

All definitions (`VPLetter`, `VPA`, `VPA.Step`, `VPA.Run`, `VPA.accepts`,
`Language.IsVPLOver`, `Language.IsVPL`, `letterVal`, `letterInv`, `proj`,
`preimage`, `IsSymmetric`) and theorem statements match upstream
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjecturesForMathlib/Computability/VisiblyPushdown.lean` and
`FormalConjectures/Arxiv/2604.22375/VisiblyPushdownGroups.lean`) verbatim,
importing `Language`, `DFA`, and `Language.IsRegular` directly from Mathlib
v4.36.0 (`Mathlib.Computability.DFA`).

## Main Results

| Result | Paper Reference | Declaration | Status & Novelty |
|---|---|---|---|
| **Conjecture 1** | Ciobanu–Turaev (2026), Conjecture 1 | `Arxiv2604_22375.isRegular_preimage_of_isVPL` | Proof of Conjecture 1 (checked open in `arXiv:2604.22375v1` and `google-deepmind/formal-conjectures` on 2026-12-12; novelty outside those sources unknown). Compared declaration assumes `X.Finite` and `Language.IsVPL` (`Fintype Γ`) and proves qualitative regularity; internal lemmas separately drop `X.Finite` and `Fintype Γ` |
| **Theorem 2** | Ciobanu–Turaev (2026), Theorem 2 | `Arxiv2604_22375.isRegular_preimage_of_isVPLOver_of_not_isSymmetric` | Proved as an immediate corollary of Conjecture 1 |
| **Theorem 1** | Ciobanu–Turaev (2026), Theorem 1 | `Arxiv2604_22375.finite_of_isVPL_preimage_one` | Proved as an immediate corollary (`S = {1}`); note that [`Rul1an/vpl-groups-lean`](https://github.com/Rul1an/vpl-groups-lean) ([`PALOMAR-2026-12-04-000095`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000095)) previously formalized Theorem 1 separately |

### Compared Declarations vs. Stronger Internal Lemmas

The three Comparator-checked declarations in `Challenge.lean` match upstream
`google-deepmind/formal-conjectures` verbatim: they retain `X.Finite` and use
`Language.IsVPL` / `Language.IsVPLOver` (which carry a finite stack alphabet
`Fintype Γ`), and they assert **qualitative** regularity (existence of a
finite-state DFA) and finiteness of `G` (without explicit cardinality bounds).

Separately inside `VisiblyPushdownGroups/Proof.lean`, the internal theorem
`VisiblyPushdownGroups.isRegular_preimage_of_isVPL_unrestricted` drops
`X.Finite` (while retaining `Language.IsVPL` with `Fintype Γ`), and the
internal private lemmas `finite_rcoset_of_both_call` and
`finite_rcoset_of_no_both_call` prove qualitative `Finite` right coset space
$H \backslash G$ of the left stabilizer
$$H = \{h \in G \mid \forall g \in G,\; h g \in S \iff g \in S\}$$
without `X.Finite` or `Fintype Γ` (requiring only `Fintype σ`). The
accompanying mathematical exposition in [PREPRINT.md](PREPRINT.md) additionally
derives the quantitative index/state/order bounds $[G : H] \le 2^{|\sigma|}$
and $|G| \le 2^{|\sigma|}$, which are established in the mathematical proof
rather than stated in the qualitative Comparator-checked Lean declarations.

## Proof Idea in Brief

Let $M$ be a VPA over $\Sigma = X \times \{\mathrm{true}, \mathrm{false}\}$ with
finite state set $\sigma$ accepting $\pi^{-1}(S)$. The proof splits into a single
exhaustive dichotomy on the partition $\mathrm{kind} : \Sigma \to \{\mathrm{call}, \mathrm{int}, \mathrm{ret}\}$:

1. **Case 1 (No generator $x \in X$ has both $x$ and $x^{-1}$ as call letters):**
   Every word over the non-call subalphabet $\Sigma_{\mathrm{nc}} = \{a \mid \mathrm{kind}(a) \neq \mathrm{call}\}$
   preserves the empty stack `[]`. Non-call words with the same empty-stack
   reachable state set $R_\emptyset(u) \subseteq \sigma$ induce the same right
   coset of $H$, so the set $C = \{H \cdot \pi(u) \mid u \in \Sigma_{\mathrm{nc}}^*\}$
   satisfies $|C| \le 2^{|\sigma|} < \infty$. For each $a \in \Sigma_{\mathrm{nc}}$,
   right multiplication by $\pi(a)$ is an injective self-map of the finite set $C$,
   hence bijective; thus its inverse $\pi(a)^{-1}$ also preserves $C$. Because
   every $x \in X$ has at least one of $x$ or $x^{-1}$ in $\Sigma_{\mathrm{nc}}$,
   both $x$ and $x^{-1}$ preserve $C$. Since $\langle X \rangle = G$ and
   $H \cdot 1 \in C$, we get $C = H \backslash G$, so $|H \backslash G| \le 2^{|\sigma|}$.

2. **Case 2 (Some generator $x \in X$ has both $x$ and $x^{-1}$ as call letters):**
   For any $m \in \mathbb{N}$, the call-only identity word
   $\mathrm{pad}_m = (x \, x^{-1})^m$ has $\pi(\mathrm{pad}_m) = 1$ and length
   $2m \ge m$. On $u \cdot \mathrm{pad}_m \cdot w$ with $|w| \le |\mathrm{pad}_m|$,
   reading $\mathrm{pad}_m$ ignores the stack left by $u$ and pushes $|\mathrm{pad}_m| \ge |w|$
   symbols above it, shielding $u$'s stack from ever being read or popped during $w$.
   Since $\pi(u \cdot \mathrm{pad}_m \cdot w) = \pi(u \cdot w)$, membership
   $u \cdot w \in \pi^{-1}(S)$ depends only on the top-state reachability set
   $R_{\mathrm{top}}(u) \subseteq \sigma$ (ignoring stack contents), giving
   $|H \backslash G| \le 2^{|\sigma|}$ directly.

## Repository Layout

- `Challenge.lean` — Compact, human-auditable statement surface (144 lines, 100% Mathlib-only imports, zero proof dependencies) declaring the upstream definitions verbatim and the 3 theorems with `sorry`.
- `VisiblyPushdownGroups/Defs.lean` — Byte-identical definitions block matching `Challenge.lean` and upstream `FormalConjectures` verbatim.
- `VisiblyPushdownGroups/Proof.lean` — Complete, warning-free, sorry-free Lean 4 `module`-system proof (`0` warnings, `0` `sorry`, `0` `native_decide`, standard axioms `[propext, Quot.sound, Classical.choice]` only).
- `VisiblyPushdownGroups.lean` — Library root re-exporting `Defs` and `Proof`.
- `Solution.lean` — Connects all 3 advertised `Arxiv2604_22375.*` declarations to their complete proofs in `VisiblyPushdownGroups.Proof`.
- `PREPRINT.md` — Standalone mathematical note presenting the proof for mathematicians.
- `comparator.json` — Palomar Comparator configuration covering all 3 theorems with `definition_names: []` and standard axioms only.
- `formalization.yaml` — Machine-validated `v0.4` Palomar metadata record.
- `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb`, `scripts/verify-comparator.sh` — Local verification scripts from `PalomarRegistry/PalomarTemplate`.

## Verification

Toolchain: `leanprover/lean4:v4.36.0` with pinned Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

`./scripts/verify-comparator.sh` runs `lake comparator` inside a `bwrap` sandbox
(Linux) with Lean's kernel plus the toolchain's bundled independent kernels
(`nanoda_bin` and `con-ron`), matching the
[Palomar submission service](https://submit.palomar-registry.org/). Locally,
`lake comparator --paranoid` passed all 6 verifier checks across 5 distinct
kernel implementations (`Lean default` and `leanchecker-paranoid`, `lean4lean`,
`nanoda_bin`, `con-leche`, and `con-ron`).

## AI-Assisted Discovery & Verification Disclosure

Prepared under the direction and review of **Luke Ivers** with AI assistance
(Google Antigravity / Gemini, with independent cross-model mathematical and
upstream-fidelity audits by OpenAI Codex and Anthropic Claude). Every theorem
passed all 6 Lean 4.36.0 comparator verifier checks (`Lean default`,
`leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron`).

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
