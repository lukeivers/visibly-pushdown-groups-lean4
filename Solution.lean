module

public import VisiblyPushdownGroups

public section

/-!
# Proved Solutions for Visibly Pushdown Languages in Groups

Connects all three advertised statements in `Challenge.lean` — Conjecture 1, Theorem 2, and
Theorem 1 of Ciobanu–Turaev (2026, `arXiv:2604.22375v1`) — to their complete, sorry-free
Lean 4.36.0 proofs in `VisiblyPushdownGroups.Proof`.
-/

namespace Arxiv.«2604.22375»

variable {G : Type*} [Group G]

theorem isRegular_preimage_of_isVPL (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (S : Set G) (h : (preimage X S).IsVPL) :
    (preimage X S).IsRegular :=
  VisiblyPushdownGroups.isRegular_preimage_of_isVPL X hX hgen S h

theorem isRegular_preimage_of_isVPLOver_of_not_isSymmetric (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) (hkind : ¬IsSymmetric kind)
    (S : Set G) (h : (preimage X S).IsVPLOver kind) : (preimage X S).IsRegular :=
  VisiblyPushdownGroups.isRegular_preimage_of_isVPLOver_of_not_isSymmetric X hX hgen kind hkind S h

theorem finite_of_isVPL_preimage_one (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (h : (preimage X {1}).IsVPL) : Finite G :=
  VisiblyPushdownGroups.finite_of_isVPL_preimage_one X hX hgen h

end Arxiv.«2604.22375»
