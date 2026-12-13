# Every Visibly Pushdown Full Preimage in a Group Is Regular

**Author:** Luke Ivers (with AI-assisted proof discovery, Lean 4 formalization, and cross-model verification)  
**Date:** December 12, 2026  
**Target:** Conjecture 1 of L. Ciobanu and D. Turaev, *Visibly Pushdown Languages in Groups* (`arXiv:2604.22375v1`, accepted to DLT 2026)

---

## Abstract

We prove Conjecture 1 of Ciobanu and Turaev (2026): for every group $G$, every generating set $X \subseteq G$, and every subset $S \subseteq G$, if the full preimage $\pi^{-1}(S) \subseteq \Sigma^*$ under the canonical epimorphism $\pi : \Sigma^* \to G$ (where $\Sigma = X \times \{\mathrm{true}, \mathrm{false}\} \cong X \sqcup X^{-1}$) is a visibly pushdown language (VPL), then $\pi^{-1}(S)$ is regular. In the mathematical proof below, neither finiteness of the generating set $X$ nor finiteness of the VPA stack alphabet $\Gamma$ is required: if $M$ is a visibly pushdown automaton with finite state set $\sigma$ recognizing $\pi^{-1}(S)$, then the left stabilizer $H = \{h \in G \mid hS = S\}$ has index $[G : H] \le 2^{|\sigma|}$, whence $\pi^{-1}(S)$ is recognized by a deterministic finite automaton with at most $2^{|\sigma|}$ states. Ciobanu and Turaev's published Theorem 2 (the non-symmetric case) and Theorem 1 (that a VPL word problem forces $G$ to be finite, with $|G| \le 2^{|\sigma|}$ in the mathematical proof) follow immediately as corollaries. In the accompanying Lean 4.36.0 formalization (`Mathlib.Computability.DFA`), `lake comparator --paranoid` (five distinct kernel implementations) checks the three **qualitative** upstream declarations matching `google-deepmind/formal-conjectures` (assuming `X.Finite` and a finite stack alphabet via `Language.IsVPL` / `Language.IsVPLOver`, asserting existence of a finite-state DFA for Conjecture 1 and Theorem 2 and finiteness of $G$ for Theorem 1, without stating the explicit $2^{|\sigma|}$ cardinality bounds); separately, internal Lean lemmas drop `X.Finite` (and, for coset finiteness, `Fintype Γ`), while the explicit $2^{|\sigma|}$ bounds belong to the mathematical proof in Section 2 below.

---

## 1. Setup and Definitions

Let $G$ be a group and $X \subseteq G$ a subset generating $G$ (i.e., $\langle X \rangle = G$). Form the formal involutive alphabet $\Sigma = X \times \{\mathrm{true}, \mathrm{false}\}$, where $(x, \mathrm{true})$ represents $x$ and $(x, \mathrm{false})$ represents $x^{-1}$, with canonical monoid epimorphism $\pi : \Sigma^* \to G$ given by multiplying letter values in order. For any subset $S \subseteq G$, its full preimage is the language
$$\pi^{-1}(S) = \{w \in \Sigma^* \mid \pi(w) \in S\}.$$

A *visibly pushdown automaton* (VPA) over $\Sigma$ consists of a partition $\mathrm{kind} : \Sigma \to \{\mathrm{call}, \mathrm{int}, \mathrm{ret}\}$, a finite set of control states $\sigma$, a stack alphabet $\Gamma$, sets of initial and accepting states $Q_0, F \subseteq \sigma$, and transition relations
$$\delta_{\mathrm{call}} \subseteq \sigma \times \Sigma_{\mathrm{call}} \times \sigma \times \Gamma, \qquad
\delta_{\mathrm{int}} \subseteq \sigma \times \Sigma_{\mathrm{int}} \times \sigma, \qquad
\delta_{\mathrm{ret}} \subseteq \sigma \times \Sigma_{\mathrm{ret}} \times (\Gamma \cup \{\bot\}) \times \sigma.$$
Reading a call letter pushes a symbol onto the stack independently of the current stack; reading an internal letter leaves the stack unchanged; reading a return letter pops the top symbol (or leaves the empty stack empty, using the $\bot$ transition). A word $w \in \Sigma^*$ is accepted by $M$ if there is a run from $(q_0, \varepsilon)$ with $q_0 \in Q_0$ to $(q_f, t)$ with $q_f \in F$ and arbitrary stack $t \in \Gamma^*$.

For a subset $S \subseteq G$, define its *left stabilizer*
$$H = \mathrm{Stab}_L(S) := \{h \in G \mid \forall g \in G,\; hg \in S \iff g \in S\}.$$
Then $H$ is a subgroup of $G$, $S$ is a union of right cosets $Hg \in H \backslash G$, and $G$ acts transitively on the right coset space $H \backslash G$ by right multiplication $(Hg) \cdot a = H(ga)$. Two elements $g_1, g_2 \in G$ lie in the same right coset $Hg_1 = Hg_2$ if and only if $g_2 g_1^{-1} \in H$, i.e.,
$$\forall y \in G,\quad g_1 y \in S \iff g_2 y \in S.$$
In particular, if $H \backslash G$ is finite, then $(H \backslash G, \cdot, H \cdot 1, \{Hg \mid g \in S\})$ defines a finite deterministic automaton over $\Sigma$ accepting $\pi^{-1}(S)$, so $\pi^{-1}(S)$ is regular.

---

## 2. Main Theorem and Proof

**Theorem (Resolution of Ciobanu–Turaev Conjecture 1).** *Let $G$ be a group, $X \subseteq G$ a generating set ($\langle X \rangle = G$), and $S \subseteq G$. Suppose $M$ is a visibly pushdown automaton over $\Sigma = X \times \{\mathrm{true}, \mathrm{false}\}$ with finite state set $\sigma$ (and arbitrary stack alphabet $\Gamma$) such that $L(M) = \pi^{-1}(S)$. Then $[G : \mathrm{Stab}_L(S)] \le 2^{|\sigma|}$. In particular, $\pi^{-1}(S)$ is a regular language.*

*Proof.* Set $H = \mathrm{Stab}_L(S)$ and $Q = H \backslash G$. We consider two exhaustive cases according to the partition $\mathrm{kind} : \Sigma \to \{\mathrm{call}, \mathrm{int}, \mathrm{ret}\}$.

### Case 1: No generator $x \in X$ has both $(x, \mathrm{true})$ and $(x, \mathrm{false})$ as call letters.

Let $\Sigma_{\mathrm{nc}} = \{a \in \Sigma \mid \mathrm{kind}(a) \neq \mathrm{call}\}$ be the subalphabet of internal and return letters. Starting from the empty stack $\varepsilon$, every step on an internal or return letter leaves the stack empty; by induction on length, every run of $M$ from $(p, \varepsilon)$ on a word $u \in \Sigma_{\mathrm{nc}}^*$ ends with empty stack $(q, \varepsilon)$.

For $u \in \Sigma_{\mathrm{nc}}^*$, define its empty-stack reachable state set
$$R_\emptyset(u) := \{q \in \sigma \mid \exists p \in Q_0,\; (p, \varepsilon) \xrightarrow{u} (q, \varepsilon)\} \subseteq \sigma.$$
Because every run on $u \in \Sigma_{\mathrm{nc}}^*$ ends at empty stack, for every suffix $w \in \Sigma^*$ we have
$$uw \in L(M) \iff \exists q \in R_\emptyset(u),\; \exists (q', t) \in F \times \Gamma^*,\; (q, \varepsilon) \xrightarrow{w} (q', t).$$
Therefore, if $u, v \in \Sigma_{\mathrm{nc}}^*$ satisfy $R_\emptyset(u) = R_\emptyset(v)$, then $uw \in \pi^{-1}(S) \iff vw \in \pi^{-1}(S)$ for all $w \in \Sigma^*$. Since $\pi : \Sigma^* \to G$ is surjective, for every $g \in G$ we may pick $w \in \Sigma^*$ with $\pi(w) = \pi(u)^{-1} g$, giving
$$g = \pi(u)\pi(w) \in S \iff \pi(v)\pi(u)^{-1} g = \pi(v)\pi(w) \in S.$$
Thus $\pi(v)\pi(u)^{-1} \in H$, i.e., $H\pi(u) = H\pi(v)$.

Consequently, choosing for each coset $c \in C := \{H \pi(u) \mid u \in \Sigma_{\mathrm{nc}}^*\} \subseteq Q$ a representative word $u_c \in \Sigma_{\mathrm{nc}}^*$ with $H\pi(u_c) = c$, the map $c \mapsto R_\emptyset(u_c)$ injects $C$ into $\mathcal{P}(\sigma)$, so $|C| \le 2^{|\sigma|} < \infty$.

Now fix any $a \in \Sigma_{\mathrm{nc}}$. For every $u \in \Sigma_{\mathrm{nc}}^*$, $ua \in \Sigma_{\mathrm{nc}}^*$, so right multiplication $\rho_{\pi(a)} : Q \to Q$ maps $C$ into $C$. Since $\rho_{\pi(a)}$ is bijective on $Q$ (with inverse $\rho_{\pi(a)^{-1}}$), its restriction $\rho_{\pi(a)}|_C : C \to C$ is an injective self-map of a *finite* set, hence bijective. Its inverse $\rho_{\pi(a)^{-1}}$ therefore also maps $C$ into $C$.

Consider the subgroup
$$K := \{g \in G \mid C \cdot g \subseteq C \text{ and } C \cdot g^{-1} \subseteq C\} \le G.$$
By our Case 1 hypothesis, for every $x \in X$ at least one of $(x, \mathrm{true})$ or $(x, \mathrm{false})$ lies in $\Sigma_{\mathrm{nc}}$, meaning at least one of $x$ or $x^{-1}$ equals $\pi(a)$ for some $a \in \Sigma_{\mathrm{nc}}$. By the previous paragraph, *both* $x$ and $x^{-1}$ preserve $C$, so $x \in K$. Thus $X \subseteq K$, and since $\langle X \rangle = G$ we conclude $K = G$. As $H \cdot 1 = H\pi(\varepsilon) \in C$, we obtain $Hg = (H \cdot 1) \cdot g \in C$ for all $g \in G$, i.e., $C = Q$. Hence $|Q| = |C| \le 2^{|\sigma|}$.

### Case 2: Some generator $x \in X$ has both $(x, \mathrm{true})$ and $(x, \mathrm{false})$ as call letters.

For every $m \in \mathbb{N}$, define the padding word
$$\mathrm{pad}_m := \big((x, \mathrm{true}), (x, \mathrm{false})\big)^m \in \Sigma^*.$$
Then $|\mathrm{pad}_m| = 2m \ge m$, $\pi(\mathrm{pad}_m) = (x x^{-1})^m = 1$, and every letter of $\mathrm{pad}_m$ is a call letter.

We use two elementary stack-isolation properties of VPAs:
1. *(Call-only independence)* If $p \in \Sigma_{\mathrm{call}}^*$, then $(q, s) \xrightarrow{p} (q', t)$ holds if and only if $t = t_0 s$ for some $t_0 \in \Gamma^*$ with $|t_0| = |p|$ and $(q, \varepsilon) \xrightarrow{p} (q', t_0)$.
2. *(Prefix shielding)* If $|w| \le |t_0|$, then $(q', t_0 s) \xrightarrow{w} (q'', t')$ holds if and only if $t' = t_1 s$ for some $t_1 \in \Gamma^*$ with $(q', t_0) \xrightarrow{w} (q'', t_1)$, because $w$ can pop at most $|w| \le |t_0|$ symbols and therefore never inspects or pops any symbol of $s$.

For any $u \in \Sigma^*$, define its *stack-forgetting* reachable state set
$$R_{\mathrm{top}}(u) := \{q \in \sigma \mid \exists p \in Q_0,\; \exists s \in \Gamma^*,\; (p, \varepsilon) \xrightarrow{u} (q, s)\} \subseteq \sigma.$$
Given any $u, w \in \Sigma^*$, let $p = \mathrm{pad}_{|w|}$. Because $\pi(p) = 1$, we have $\pi(u w) = \pi(u p w)$, so $u w \in L(M) \iff u p w \in L(M)$. Combining properties (1) and (2) (since $|t_0| = |p| \ge |w|$), a run $(p_0, \varepsilon) \xrightarrow{u} (q, s) \xrightarrow{p} (q', t_0 s) \xrightarrow{w} (q'', t_1 s)$ exists if and only if $q \in R_{\mathrm{top}}(u)$ and there exists an accepting run $(q, \varepsilon) \xrightarrow{p w} (q'', t_1)$. Hence
$$u w \in L(M) \iff \exists q \in R_{\mathrm{top}}(u),\; \exists (q'', t_1) \in F \times \Gamma^*,\; (q, \varepsilon) \xrightarrow{p w} (q'', t_1).$$
Therefore, $R_{\mathrm{top}}(u) = R_{\mathrm{top}}(v)$ implies $uw \in \pi^{-1}(S) \iff vw \in \pi^{-1}(S)$ for all $w \in \Sigma^*$, which as in Case 1 yields $H\pi(u) = H\pi(v)$. Since $\pi : \Sigma^* \to G$ is surjective, choosing for each coset $c \in Q = H \backslash G$ a representative word $u_c \in \Sigma^*$ with $H\pi(u_c) = c$, the map $c \mapsto R_{\mathrm{top}}(u_c)$ injects $Q$ into $\mathcal{P}(\sigma)$, giving $|Q| \le 2^{|\sigma|}$.

### Conclusion

In both cases $|H \backslash G| \le 2^{|\sigma|} < \infty$, so $\pi^{-1}(S)$ is accepted by the finite DFA on $H \backslash G$ with transition $(Hg, a) \mapsto H(g\pi(a))$, start state $H \cdot 1$, and accepting set $\{Hg \mid g \in S\}$. $\square$

---

## 3. Corollaries

1. **Theorem 2 (Ciobanu–Turaev, 2026):** Every $\mathrm{VPL}$ full preimage $\pi^{-1}(S)$ over a non-symmetric partition is regular. *(Immediate special case: the non-symmetry hypothesis is unnecessary.)*
2. **Theorem 1 (Ciobanu–Turaev, 2026):** If the word problem $\pi^{-1}(\{1\})$ of $G$ is a VPL (accepted by a VPA with $|\sigma|$ states), then $G$ is finite with $|G| \le 2^{|\sigma|}$. *(Proof: for $S = \{1\}$, $\mathrm{Stab}_L(\{1\}) = \{1\}$, so $H \backslash G \cong G$ is finite.)*

---

## 4. Machine Verification

All definitions and theorems are formalized in Lean 4.36.0 (`Mathlib v4.36.0`) in this repository:
- `Challenge.lean` reproduces the definitions and statements from `google-deepmind/formal-conjectures` (`FormalConjecturesForMathlib/Computability/VisiblyPushdown.lean` and `FormalConjectures/Arxiv/2604.22375/VisiblyPushdownGroups.lean`) against `Mathlib.Computability.DFA`.
- `VisiblyPushdownGroups/Proof.lean` and `Solution.lean` prove all three theorems with zero `sorry`, zero `native_decide`, zero warnings, and standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) only. (Note: the public Lean theorem uses `Language.IsVPL` with `Fintype Γ` to match upstream, while the private coset-finiteness lemmas omit `X.Finite` and `Fintype Γ` and establish `Finite` directly rather than stating the explicit $2^{|\sigma|}$ cardinality bound.)
- The proof passes `lake comparator --paranoid` across all 6 verifier checks / 5 distinct kernels: Lean's default kernel and `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron`.
