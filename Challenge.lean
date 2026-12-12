module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Visibly Pushdown Languages in Groups — Ciobanu–Turaev (2026) Conjecture 1

Trusted statement surface for the universal resolution of Conjecture 1 (together with
Theorem 2 and Theorem 1 as corollaries) of Laura Ciobanu and Daniel Turaev,
*Visibly Pushdown Languages in Groups* (`arXiv:2604.22375v1`, accepted to DLT 2026).

All definitions below reproduce upstream `FormalConjecturesForMathlib/Computability/VisiblyPushdown.lean`
and `FormalConjectures/Arxiv/2604.22375/VisiblyPushdownGroups.lean` verbatim against Mathlib's
`Mathlib.Computability.DFA`.
-/

/-- The role of a letter in a visibly pushdown alphabet. -/
inductive VPLetter
  /-- A call letter pushes a stack symbol. -/
  | call
  /-- An internal letter does not touch the stack. -/
  | int
  /-- A return letter pops a stack symbol. -/
  | ret
  deriving DecidableEq

/-- A nondeterministic visibly pushdown automaton over the alphabet `α`, with states `σ` and stack
symbols `Γ`. The map `kind` splits the alphabet into call, internal and return letters. -/
structure VPA (α : Type*) (σ : Type*) (Γ : Type*) where
  /-- The role of each letter. -/
  kind : α → VPLetter
  /-- The initial states. -/
  start : Set σ
  /-- The final states. -/
  accept : Set σ
  /-- The transitions on a call letter: the next state and the pushed stack symbol. -/
  call : σ → α → Set (σ × Γ)
  /-- The transitions on an internal letter. -/
  int : σ → α → Set σ
  /-- The transitions on a return letter, given the popped stack symbol, or `none` on the empty
  stack. -/
  ret : σ → α → Option Γ → Set σ

namespace VPA

variable {α σ Γ : Type*} (M : VPA α σ Γ)

/-- One step of `M` between configurations (state, stack). The head of the list is the top of
the stack. -/
def Step : σ × List Γ → α → σ × List Γ → Prop
  | (p, s), a, (q, t) =>
    match M.kind a, s with
    | .call, _ => ∃ γ, (q, γ) ∈ M.call p a ∧ t = γ :: s
    | .int, _ => q ∈ M.int p a ∧ t = s
    | .ret, [] => q ∈ M.ret p a none ∧ t = []
    | .ret, γ :: s' => q ∈ M.ret p a (some γ) ∧ t = s'

/-- `M.Run c w d` holds when reading the word `w` can take `M` from the configuration `c` to the
configuration `d`. -/
def Run : σ × List Γ → List α → σ × List Γ → Prop
  | c, [], d => d = c
  | c, a :: w, d => ∃ e, M.Step c a e ∧ Run e w d

/-- The language of `M`: the words with a run from an initial state and the empty stack to a
final state. -/
def accepts : Language α :=
  {w | ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept}

end VPA

namespace Language

variable {α : Type*}

/-- `L` is a visibly pushdown language over the split `kind` of its alphabet: some visibly
pushdown automaton with this split and finitely many states and stack symbols accepts `L`. -/
def IsVPLOver (kind : α → VPLetter) (L : Language α) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : VPA α σ Γ), M.kind = kind ∧ M.accepts = L

/-- `L` is a visibly pushdown language: it is a visibly pushdown language over some split of its
alphabet into call, internal and return letters. -/
def IsVPL (L : Language α) : Prop :=
  ∃ kind : α → VPLetter, L.IsVPLOver kind

end Language

namespace Arxiv.«2604.22375»

variable {G : Type*} [Group G]

/-- The group element of a letter of $\Sigma$: `(x, true)` stands for $x$ and `(x, false)` for
$x^{-1}$. -/
def letterVal {X : Set G} (a : X × Bool) : G :=
  if a.2 then a.1 else (a.1 : G)⁻¹

/-- The formal inverse of a letter of $\Sigma$. -/
def letterInv {X : Set G} (a : X × Bool) : X × Bool :=
  (a.1, !a.2)

/-- The canonical projection $\pi : \Sigma^* \to G$. -/
def proj (X : Set G) (w : List (X × Bool)) : G :=
  (w.map letterVal).prod

/-- The full preimage $\pi^{-1}(S) \subseteq \Sigma^*$ of a set $S \subseteq G$. -/
def preimage (X : Set G) (S : Set G) : Language (X × Bool) :=
  {w | proj X w ∈ S}

/-- A split of $\Sigma$ into call, internal and return letters is *symmetric* if every call
letter has infinite order in $G$, the formal inverse of every call letter is a return letter, and
the formal inverse of every return letter is a call letter. -/
def IsSymmetric {X : Set G} (kind : X × Bool → VPLetter) : Prop :=
  (∀ a, kind a = .call → ¬IsOfFinOrder (letterVal a)) ∧
    (∀ a, kind a = .call → kind (letterInv a) = .ret) ∧
    (∀ a, kind a = .ret → kind (letterInv a) = .call)

/-- **Conjecture 1 (Ciobanu–Turaev, 2026).** In every group, every $\mathrm{VPL}^\forall$ set is
recognisable: if $G$ has a finite generating set $X$ and the full preimage $\pi^{-1}(S)$ of
$S \subseteq G$ is a visibly pushdown language, then $\pi^{-1}(S)$ is regular. -/
theorem isRegular_preimage_of_isVPL (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (S : Set G) (h : (preimage X S).IsVPL) :
    (preimage X S).IsRegular := by
  sorry

/-- **Theorem 2 (Ciobanu–Turaev, 2026).** If $\pi^{-1}(S)$ is a visibly pushdown language over a
non-symmetric alphabet split, then $\pi^{-1}(S)$ is regular. -/
theorem isRegular_preimage_of_isVPLOver_of_not_isSymmetric (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) (hkind : ¬IsSymmetric kind)
    (S : Set G) (h : (preimage X S).IsVPLOver kind) : (preimage X S).IsRegular := by
  sorry

/-- **Theorem 1 (Ciobanu–Turaev, 2026).** If the word problem $\pi^{-1}(\{1\})$ of $G$ is a
visibly pushdown language, then $G$ is finite. -/
theorem finite_of_isVPL_preimage_one (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (h : (preimage X {1}).IsVPL) : Finite G := by
  sorry

end Arxiv.«2604.22375»
