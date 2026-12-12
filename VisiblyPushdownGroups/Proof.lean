module

public import VisiblyPushdownGroups.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Universal Proof of Ciobanu–Turaev (2026) Conjecture 1

Proves Conjecture 1 (`isRegular_preimage_of_isVPL`), together with Theorem 2
(`isRegular_preimage_of_isVPLOver_of_not_isSymmetric`) and Theorem 1
(`finite_of_isVPL_preimage_one`) of Laura Ciobanu and Daniel Turaev,
*Visibly Pushdown Languages in Groups* (`arXiv:2604.22375v1`, 2026).

Notice that the proof does not even use the finiteness hypothesis `X.Finite` on the generating
set `X`, nor does it use `Fintype Γ` on the stack alphabet `Γ` — only `Fintype σ` on the VPA's
control states and `Subgroup.closure X = ⊤`.

## Proof Overview

Given a VPA `M` over `X × Bool` with finite state set `σ` accepting `preimage X S`, let
`H = {h ∈ G | ∀ g, h * g ∈ S ↔ g ∈ S}` be the left stabilizer of `S` in `G`, and let
`RCoset S = H \ G` be the set of right cosets of `H`. We show `Finite (RCoset S)` by an
exhaustive dichotomy on `M.kind`:

1. **Case 1 (No `x ∈ X` has both `(x, true)` and `(x, false)` as call letters):**
   Words over non-call letters `Σ_nc = {a | M.kind a ≠ .call}` preserve the empty stack `[]`.
   Hence non-call words with the same empty-stack reachable state set `Rempty u ⊆ σ` have
   identical left quotients in `M.accepts = preimage X S`, so their images lie in the same right
   coset of `H`. The set `C ⊆ RCoset S` of cosets reached by `Σ_nc*` therefore satisfies
   `|C| ≤ 2^|σ| < ∞`. For each `a ∈ Σ_nc`, right multiplication by `letterVal a` is an injective
   self-map of the finite set `C`, hence bijective, so its inverse `(letterVal a)⁻¹` also
   preserves `C`. Because every `x ∈ X` has at least one of `(x, true)` or `(x, false)` in
   `Σ_nc`, both `x` and `x⁻¹` preserve `C`. Since `X` generates `G` and `H · 1 ∈ C`, we get
   `C = Set.univ`, so `RCoset S` is finite.

2. **Case 2 (Some `x ∈ X` has both `(x, true)` and `(x, false)` as call letters):**
   For any `m : ℕ`, the call-only word `pad = [(x, true), (x, false)]^m` has `proj X pad = 1`
   and length `2m ≥ m`. On `u ++ pad ++ w` with `|w| ≤ |pad|`, reading `pad` ignores the stack
   left by `u` and pushes `|pad| ≥ |w|` symbols on top of it, so the subsequent run on `w` can
   never inspect or pop below the stack left by `u`. Because `proj X (u ++ pad ++ w) = proj X (u ++ w)`,
   acceptance of `u ++ w` depends only on the top-state reachability set `Rtop u ⊆ σ` (ignoring
   the stack). Thus `|RCoset S| ≤ 2^|σ| < ∞`.

In both cases `RCoset S` is finite, and `S` is a union of right cosets of `H`, giving an explicit
finite DFA on `Fin |RCoset S|` accepting `preimage X S`.
-/

namespace VisiblyPushdownGroups

open Arxiv.«2604.22375»

section ProofHelpers

private lemma vpa_run_nil {α σ Γ : Type*} (M : VPA α σ Γ) {c d : σ × List Γ} :
    M.Run c [] d ↔ d = c :=
  Iff.rfl

private lemma vpa_run_cons {α σ Γ : Type*} (M : VPA α σ Γ) {c d : σ × List Γ} {a : α}
    {w : List α} :
    M.Run c (a :: w) d ↔ ∃ e, M.Step c a e ∧ M.Run e w d :=
  Iff.rfl

private lemma vpa_run_append {α σ Γ : Type*} (M : VPA α σ Γ) {c d : σ × List Γ}
    {u v : List α} :
    M.Run c (u ++ v) d ↔ ∃ e, M.Run c u e ∧ M.Run e v d := by
  induction u generalizing c with
  | nil => simp [vpa_run_nil]
  | cons a u ih =>
    simp only [List.cons_append, vpa_run_cons, ih]
    constructor
    · rintro ⟨e, he, f, hf, hd⟩
      exact ⟨f, ⟨e, he, hf⟩, hd⟩
    · rintro ⟨f, ⟨e, he, hf⟩, hd⟩
      exact ⟨e, he, f, hf, hd⟩

private lemma vpa_mem_accepts {α σ Γ : Type*} (M : VPA α σ Γ) {w : List α} :
    w ∈ M.accepts ↔ ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept :=
  Iff.rfl

variable {G : Type*} [Group G]

private lemma mem_preimage_iff (X S : Set G) (w : List (X × Bool)) :
    w ∈ preimage X S ↔ proj X w ∈ S := Iff.rfl

private lemma proj_nil (X : Set G) : proj X [] = 1 := by
  simp [proj]

private lemma proj_append (X : Set G) (u v : List (X × Bool)) :
    proj X (u ++ v) = proj X u * proj X v := by
  simp [proj]

private lemma proj_singleton (X : Set G) (a : X × Bool) :
    proj X [a] = letterVal a := by
  simp [proj]

private lemma letterVal_letterInv {X : Set G} (a : X × Bool) :
    letterVal (letterInv a) = (letterVal a)⁻¹ := by
  rcases a with ⟨x, b⟩
  cases b <;> simp [letterVal, letterInv]

private lemma proj_surjective {X : Set G} (hgen : Subgroup.closure X = ⊤) (g : G) :
    ∃ w : List (X × Bool), proj X w = g := by
  let K : Subgroup G :=
    { carrier := Set.range (proj X)
      one_mem' := ⟨[], proj_nil X⟩
      mul_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u ++ v, proj_append X u v⟩
      inv_mem' := by
        rintro _ ⟨w, rfl⟩
        refine ⟨(w.map letterInv).reverse, ?_⟩
        induction w with
        | nil => simp [proj]
        | cons a ws ih =>
          rw [List.map_cons, List.reverse_cons, proj_append, proj_singleton,
            letterVal_letterInv, ih]
          simp [proj, mul_inv_rev] }
  have hXK : X ⊆ (K : Set G) := by
    intro x hx
    exact ⟨[(⟨x, hx⟩, true)], by simp [proj, letterVal]⟩
  have htop : K = ⊤ := eq_top_iff.2 (hgen ▸ (Subgroup.closure_le K).2 hXK)
  have hg : g ∈ K := htop ▸ Subgroup.mem_top g
  exact hg

/-- Left stabilizer of `S` in `G`. -/
private def leftStab (S : Set G) : Subgroup G where
  carrier := {h : G | ∀ g : G, h * g ∈ S ↔ g ∈ S}
  one_mem' := by intro g; simp
  mul_mem' := by
    intro h₁ h₂ hh₁ hh₂ g
    rw [mul_assoc, hh₁, hh₂]
  inv_mem' := by
    intro h hh g
    simpa [mul_inv_cancel_left] using (hh (h⁻¹ * g)).symm

/-- Right-coset equivalence relation modulo `leftStab S`: `g₁ ~ g₂ ↔ g₂ * g₁⁻¹ ∈ leftStab S`. -/
private def rcosetSetoid (S : Set G) : Setoid G where
  r g₁ g₂ := g₂ * g₁⁻¹ ∈ leftStab S
  iseqv :=
    { refl := fun g => by simp
      symm := fun {g₁ g₂} h => by
        have h' : (g₂ * g₁⁻¹)⁻¹ ∈ leftStab S := (leftStab S).inv_mem h
        simpa [mul_inv_rev] using h'
      trans := fun {g₁ g₂ g₃} h₁₂ h₂₃ => by
        have h' : (g₃ * g₂⁻¹) * (g₂ * g₁⁻¹) ∈ leftStab S := (leftStab S).mul_mem h₂₃ h₁₂
        simpa [mul_assoc] using h' }

private abbrev RCoset (S : Set G) := Quotient (rcosetSetoid S)

private def rcosetMulRight (S : Set G) (a : G) : RCoset S → RCoset S :=
  Quotient.map (fun g => g * a) (fun g₁ g₂ (h : g₂ * g₁⁻¹ ∈ leftStab S) => by
    show (g₂ * a) * (g₁ * a)⁻¹ ∈ leftStab S
    simpa [mul_assoc] using h)

private lemma rcosetMulRight_mk (S : Set G) (g a : G) :
    rcosetMulRight S a (Quotient.mk (rcosetSetoid S) g) =
      Quotient.mk (rcosetSetoid S) (g * a) := rfl

private lemma rcosetMulRight_comp (S : Set G) (a b : G) (c : RCoset S) :
    rcosetMulRight S b (rcosetMulRight S a c) = rcosetMulRight S (a * b) c := by
  induction c using Quotient.ind with
  | _ g => simp [rcosetMulRight_mk, mul_assoc]

private lemma rcosetMulRight_one (S : Set G) (c : RCoset S) :
    rcosetMulRight S 1 c = c := by
  induction c using Quotient.ind with
  | _ g => simp [rcosetMulRight_mk]

private lemma rcosetMulRight_injective (S : Set G) (a : G) :
    Function.Injective (rcosetMulRight S a) := by
  intro c₁ c₂ h
  have h' := congrArg (rcosetMulRight S a⁻¹) h
  simpa [rcosetMulRight_comp, rcosetMulRight_one] using h'

private lemma rcoset_mem_S_iff (S : Set G) {g₁ g₂ : G}
    (h : (rcosetSetoid S).r g₁ g₂) : g₁ ∈ S ↔ g₂ ∈ S := by
  have h' := h g₁
  simpa [inv_mul_cancel_right] using h'.symm

private def rcosetAccept (S : Set G) : Set (RCoset S) :=
  {c | Quotient.lift (fun g => g ∈ S) (fun _ _ h => propext (rcoset_mem_S_iff S h)) c}

private lemma mem_rcosetAccept_mk (S : Set G) (g : G) :
    Quotient.mk (rcosetSetoid S) g ∈ rcosetAccept S ↔ g ∈ S := Iff.rfl

/-- If the quotient `RCoset S` is finite, then `preimage X S` is regular. -/
private lemma isRegular_of_finite_rcoset (X S : Set G) [Finite (RCoset S)] :
    (preimage X S).IsRegular := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (RCoset S)
  let D : DFA (X × Bool) (Fin k) :=
    { step := fun q a => e (rcosetMulRight S (letterVal a) (e.symm q))
      start := e (Quotient.mk (rcosetSetoid S) 1)
      accept := {q | e.symm q ∈ rcosetAccept S} }
  refine ⟨Fin k, inferInstance, D, ?_⟩
  have heval : ∀ (w : List (X × Bool)) (c : RCoset S),
      D.evalFrom (e c) w = e (rcosetMulRight S (proj X w) c) := by
    intro w
    induction w with
    | nil =>
      intro c
      simp [DFA.evalFrom, proj_nil, rcosetMulRight_one]
    | cons a ws ih =>
      intro c
      rw [DFA.evalFrom_cons]
      have hstep : D.step (e c) a = e (rcosetMulRight S (letterVal a) c) := by
        simp [D]
      rw [hstep, ih]
      simp [rcosetMulRight_comp, proj]
  ext w
  rw [DFA.mem_accepts, DFA.eval, heval, mem_preimage_iff]
  simp [D, rcosetMulRight_mk, mem_rcosetAccept_mk]

/-- Empty-stack invariance for words without call letters. -/
private lemma run_empty_of_no_call {α σ Γ : Type*} (M : VPA α σ Γ)
    {u : List α} (hu : ∀ a ∈ u, M.kind a ≠ .call) {p q : σ} {t : List Γ}
    (hrun : M.Run (p, []) u (q, t)) : t = [] := by
  induction u generalizing p with
  | nil =>
    simp only [vpa_run_nil, Prod.mk.injEq] at hrun
    exact hrun.2
  | cons a rest ih =>
    rw [vpa_run_cons] at hrun
    obtain ⟨⟨r, s⟩, hstep, hrest⟩ := hrun
    have ha : M.kind a ≠ .call := hu a (by simp)
    have hs : s = [] := by
      unfold VPA.Step at hstep
      cases hk : M.kind a with
      | call => exact (ha hk).elim
      | int =>
        simp [hk] at hstep
        exact hstep.2
      | ret =>
        simp [hk] at hstep
        exact hstep.2
    subst hs
    exact ih (fun b hb => hu b (by simp [hb])) hrest

/-- Call-only words ignore the initial stack and push a stack prefix of equal length. -/
private lemma run_all_call_iff {α σ Γ : Type*} (M : VPA α σ Γ)
    {u : List α} (hu : ∀ a ∈ u, M.kind a = .call) :
    ∀ {p q : σ} {s t : List Γ},
      M.Run (p, s) u (q, t) ↔
        ∃ t₀ : List Γ, t₀.length = u.length ∧ t = t₀ ++ s ∧ M.Run (p, []) u (q, t₀) := by
  induction u with
  | nil =>
    intro p q s t
    simp only [vpa_run_nil, Prod.mk.injEq, List.length_nil]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl, rfl, rfl⟩
    · rintro ⟨t₀, ht₀, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    have ha : M.kind a = .call := hu a (by simp)
    have hrest : ∀ b ∈ rest, M.kind b = .call := fun b hb => hu b (by simp [hb])
    intro p q s t
    constructor
    · intro h
      rw [vpa_run_cons] at h
      obtain ⟨⟨r, s₁⟩, hstep, hrun⟩ := h
      unfold VPA.Step at hstep
      simp only [ha] at hstep
      obtain ⟨γ, hγ, rfl⟩ := hstep
      obtain ⟨t₁, hlen₁, rfl, hrun₁⟩ := (ih hrest).1 hrun
      refine ⟨t₁ ++ [γ], by simp [hlen₁], by simp [List.append_assoc], ?_⟩
      rw [vpa_run_cons]
      refine ⟨(r, [γ]), ?_, ?_⟩
      · simp only [VPA.Step, ha]; exact ⟨γ, hγ, rfl⟩
      · exact (ih hrest).2 ⟨t₁, hlen₁, rfl, hrun₁⟩
    · rintro ⟨t₀, hlen₀, rfl, hrun₀⟩
      rw [vpa_run_cons] at hrun₀
      obtain ⟨⟨r, s₁⟩, hstep, hrun⟩ := hrun₀
      unfold VPA.Step at hstep
      simp only [ha] at hstep
      obtain ⟨γ, hγ, rfl⟩ := hstep
      obtain ⟨t₁, hlen₁, rfl, hrun₁⟩ := (ih hrest).1 hrun
      rw [vpa_run_cons]
      refine ⟨(r, γ :: s), ?_, ?_⟩
      · simp only [VPA.Step, ha]; exact ⟨γ, hγ, rfl⟩
      · have hrun' := (ih hrest (s := γ :: s)).2 ⟨t₁, hlen₁, rfl, hrun₁⟩
        simpa [List.append_assoc] using hrun'

/-- A run on `w` starting from stack `t₀ ++ s` with `w.length ≤ t₀.length` never touches `s`. -/
private lemma run_append_stack_iff {α σ Γ : Type*} (M : VPA α σ Γ) (w : List α) :
    ∀ {p q : σ} {t₀ s t' : List Γ}, w.length ≤ t₀.length →
      (M.Run (p, t₀ ++ s) w (q, t') ↔
        ∃ t₁ : List Γ, t' = t₁ ++ s ∧ M.Run (p, t₀) w (q, t₁)) := by
  induction w with
  | nil =>
    intro p q t₀ s t' _
    simp only [vpa_run_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨t₀, rfl, rfl, rfl⟩
    · rintro ⟨t₁, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    intro p q t₀ s t' hlen
    rw [vpa_run_cons]
    cases hk : M.kind a with
    | call =>
      constructor
      · rintro ⟨⟨r, s₁⟩, hstep, hrun⟩
        unfold VPA.Step at hstep; simp only [hk] at hstep
        obtain ⟨γ, hγ, rfl⟩ := hstep
        have hlen' : rest.length ≤ (γ :: t₀).length := by simp at hlen ⊢; omega
        obtain ⟨t₁, rfl, hrun₁⟩ := (ih (t₀ := γ :: t₀) (s := s) hlen').1 hrun
        refine ⟨t₁, rfl, ?_⟩
        rw [vpa_run_cons]
        exact ⟨(r, γ :: t₀), by simp only [VPA.Step, hk]; exact ⟨γ, hγ, rfl⟩, hrun₁⟩
      · rintro ⟨t₁, rfl, hrun₀⟩
        rw [vpa_run_cons] at hrun₀
        obtain ⟨⟨r, s₁⟩, hstep, hrun⟩ := hrun₀
        unfold VPA.Step at hstep; simp only [hk] at hstep
        obtain ⟨γ, hγ, rfl⟩ := hstep
        have hlen' : rest.length ≤ (γ :: t₀).length := by simp at hlen ⊢; omega
        refine ⟨(r, (γ :: t₀) ++ s), by simp only [VPA.Step, hk]; exact ⟨γ, hγ, rfl⟩, ?_⟩
        exact (ih (t₀ := γ :: t₀) (s := s) hlen').2 ⟨t₁, rfl, hrun⟩
    | int =>
      have hlen' : rest.length ≤ t₀.length := by simp at hlen; omega
      constructor
      · rintro ⟨⟨r, s₁⟩, hstep, hrun⟩
        unfold VPA.Step at hstep; simp only [hk] at hstep
        obtain ⟨hr, rfl⟩ := hstep
        obtain ⟨t₁, rfl, hrun₁⟩ := (ih (t₀ := t₀) (s := s) hlen').1 hrun
        refine ⟨t₁, rfl, ?_⟩
        rw [vpa_run_cons]
        exact ⟨(r, t₀), by simpa [VPA.Step, hk] using hr, hrun₁⟩
      · rintro ⟨t₁, rfl, hrun₀⟩
        rw [vpa_run_cons] at hrun₀
        obtain ⟨⟨r, s₁⟩, hstep, hrun⟩ := hrun₀
        unfold VPA.Step at hstep; simp only [hk] at hstep
        obtain ⟨hr, hseq⟩ := hstep
        rw [hseq] at hrun
        refine ⟨(r, t₀ ++ s), by simpa [VPA.Step, hk] using hr, ?_⟩
        exact (ih (t₀ := t₀) (s := s) hlen').2 ⟨t₁, rfl, hrun⟩
    | ret =>
      cases t₀ with
      | nil => simp at hlen
      | cons γ t₀' =>
        have hlen' : rest.length ≤ t₀'.length := by simp at hlen; omega
        constructor
        · rintro ⟨⟨r, s₁⟩, hstep, hrun⟩
          unfold VPA.Step at hstep; simp only [hk, List.cons_append] at hstep
          obtain ⟨hr, rfl⟩ := hstep
          obtain ⟨t₁, rfl, hrun₁⟩ := (ih (t₀ := t₀') (s := s) hlen').1 hrun
          refine ⟨t₁, rfl, ?_⟩
          rw [vpa_run_cons]
          exact ⟨(r, t₀'), by simpa [VPA.Step, hk] using hr, hrun₁⟩
        · rintro ⟨t₁, rfl, hrun₀⟩
          rw [vpa_run_cons] at hrun₀
          obtain ⟨⟨r, s₁⟩, hstep, hrun⟩ := hrun₀
          unfold VPA.Step at hstep; simp only [hk] at hstep
          obtain ⟨hr, hseq⟩ := hstep
          rw [hseq] at hrun
          refine ⟨(r, t₀' ++ s), by simpa [VPA.Step, hk, List.cons_append] using hr, ?_⟩
          exact (ih (t₀ := t₀') (s := s) hlen').2 ⟨t₁, rfl, hrun⟩

/-- Case 2 helper: if some `x : X` has both `(x, true)` and `(x, false)` as call letters,
then `RCoset S` is finite. -/
private lemma finite_rcoset_of_both_call {X S : Set G} (hgen : Subgroup.closure X = ⊤)
    {σ Γ : Type} [Fintype σ] (M : VPA (X × Bool) σ Γ) (hacc : M.accepts = preimage X S)
    (x : X) (ht : M.kind (x, true) = .call) (hf : M.kind (x, false) = .call) :
    Finite (RCoset S) := by
  let Rtop : List (X × Bool) → Set σ :=
    fun u => {q : σ | ∃ p ∈ M.start, ∃ s : List Γ, M.Run (p, []) u (q, s)}
  have hpad_prop : ∀ m : ℕ, ∃ pad : List (X × Bool),
      m ≤ pad.length ∧ proj X pad = 1 ∧ ∀ a ∈ pad, M.kind a = .call := by
    intro m
    induction m with
    | zero => exact ⟨[], le_rfl, proj_nil X, by simp⟩
    | succ m ih =>
      obtain ⟨pad, hlen, hproj, hcall⟩ := ih
      refine ⟨(x, true) :: (x, false) :: pad, by simp; omega, ?_, ?_⟩
      · have h2 : proj X [(x, true), (x, false)] = 1 := by
          simp [proj, letterVal]
        have : (x, true) :: (x, false) :: pad = [(x, true), (x, false)] ++ pad := rfl
        rw [this, proj_append, h2, hproj, one_mul]
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact ht
        · exact hf
        · exact hcall a ha
  have hmem_iff : ∀ (u w : List (X × Bool)) (pad : List (X × Bool)),
      w.length ≤ pad.length → proj X pad = 1 → (∀ a ∈ pad, M.kind a = .call) →
      (u ++ w ∈ M.accepts ↔
        ∃ q ∈ Rtop u, ∃ d : σ × List Γ, M.Run (q, []) (pad ++ w) d ∧ d.1 ∈ M.accept) := by
    intro u w pad hlen hproj hcall
    have hpre : u ++ w ∈ M.accepts ↔ u ++ (pad ++ w) ∈ M.accepts := by
      rw [hacc, mem_preimage_iff, mem_preimage_iff, proj_append, proj_append, proj_append, hproj,
        one_mul]
    rw [hpre, vpa_mem_accepts]
    constructor
    · rintro ⟨p, hp, ⟨q'', t'⟩, hrun, hq''⟩
      rw [vpa_run_append] at hrun
      obtain ⟨⟨q, s⟩, hru, hrpw⟩ := hrun
      rw [vpa_run_append] at hrpw
      obtain ⟨⟨q', t⟩, hrp, hrw⟩ := hrpw
      obtain ⟨t₀, ht₀len, rfl, hrp₀⟩ := (run_all_call_iff M hcall).1 hrp
      obtain ⟨t₁, rfl, hrw₀⟩ :=
        (run_append_stack_iff M w (t₀ := t₀) (s := s) (by omega)).1 hrw
      refine ⟨q, ⟨p, hp, s, hru⟩, (q'', t₁), ?_, hq''⟩
      rw [vpa_run_append]
      exact ⟨(q', t₀), hrp₀, hrw₀⟩
    · rintro ⟨q, ⟨p, hp, s, hru⟩, ⟨q'', t₁⟩, hrpw₀, hq''⟩
      rw [vpa_run_append] at hrpw₀
      obtain ⟨⟨q', t₀⟩, hrp₀, hrw₀⟩ := hrpw₀
      have ht₀len : t₀.length = pad.length := by
        obtain ⟨t₀', ht₀'len, ht₀eq, _⟩ := (run_all_call_iff M hcall (s := [])).1 hrp₀
        simp at ht₀eq
        rw [ht₀eq, ht₀'len]
      have hrp : M.Run (q, s) pad (q', t₀ ++ s) :=
        (run_all_call_iff M hcall).2 ⟨t₀, ht₀len, rfl, hrp₀⟩
      have hrw : M.Run (q', t₀ ++ s) w (q'', t₁ ++ s) :=
        (run_append_stack_iff M w (t₀ := t₀) (s := s) (by omega)).2 ⟨t₁, rfl, hrw₀⟩
      refine ⟨p, hp, (q'', t₁ ++ s), ?_, hq''⟩
      rw [vpa_run_append]
      refine ⟨(q, s), hru, ?_⟩
      rw [vpa_run_append]
      exact ⟨(q', t₀ ++ s), hrp, hrw⟩
  have hRtop_eq : ∀ u v : List (X × Bool), Rtop u = Rtop v →
      Quotient.mk (rcosetSetoid S) (proj X u) = Quotient.mk (rcosetSetoid S) (proj X v) := by
    intro u v hR
    apply Quotient.sound
    show proj X v * (proj X u)⁻¹ ∈ leftStab S
    intro g
    obtain ⟨w, hw⟩ := proj_surjective hgen ((proj X u)⁻¹ * g)
    obtain ⟨pad, hlen, hproj, hcall⟩ := hpad_prop w.length
    have hiff : u ++ w ∈ M.accepts ↔ v ++ w ∈ M.accepts := by
      rw [hmem_iff u w pad hlen hproj hcall, hmem_iff v w pad hlen hproj hcall, hR]
    rw [hacc, mem_preimage_iff, mem_preimage_iff, proj_append, proj_append, hw,
      mul_inv_cancel_left] at hiff
    simpa [mul_assoc] using hiff.symm
  have hsurj : ∀ c : RCoset S, ∃ u : List (X × Bool),
      Quotient.mk (rcosetSetoid S) (proj X u) = c := by
    intro c
    induction c using Quotient.ind with
    | _ g =>
      obtain ⟨u, rfl⟩ := proj_surjective hgen g
      exact ⟨u, rfl⟩
  choose f hf using hsurj
  have hinj : Function.Injective (fun c : RCoset S => Rtop (f c)) := by
    intro c₁ c₂ heq
    rw [← hf c₁, ← hf c₂]
    exact hRtop_eq (f c₁) (f c₂) heq
  exact Finite.of_injective _ hinj

/-- Case 1 helper: if no `x : X` has both `(x, true)` and `(x, false)` as call letters,
then `RCoset S` is finite. -/
private lemma finite_rcoset_of_no_both_call {X S : Set G} (hgen : Subgroup.closure X = ⊤)
    {σ Γ : Type} [Fintype σ] (M : VPA (X × Bool) σ Γ) (hacc : M.accepts = preimage X S)
    (hno : ∀ x : X, ¬ (M.kind (x, true) = .call ∧ M.kind (x, false) = .call)) :
    Finite (RCoset S) := by
  let NonCall : Type _ := {u : List (X × Bool) // ∀ a ∈ u, M.kind a ≠ .call}
  let Rempty : NonCall → Set σ :=
    fun u => {q : σ | ∃ p ∈ M.start, M.Run (p, []) u.1 (q, [])}
  have hmem_iff : ∀ (u : NonCall) (w : List (X × Bool)),
      u.1 ++ w ∈ M.accepts ↔
        ∃ q ∈ Rempty u, ∃ d : σ × List Γ, M.Run (q, []) w d ∧ d.1 ∈ M.accept := by
    intro u w
    rw [vpa_mem_accepts]
    constructor
    · rintro ⟨p, hp, d, hrun, hd⟩
      rw [vpa_run_append] at hrun
      obtain ⟨⟨q, s⟩, hru, hrw⟩ := hrun
      have hs : s = [] := run_empty_of_no_call M u.2 hru
      subst hs
      exact ⟨q, ⟨p, hp, hru⟩, d, hrw, hd⟩
    · rintro ⟨q, ⟨p, hp, hru⟩, d, hrw, hd⟩
      refine ⟨p, hp, d, ?_, hd⟩
      rw [vpa_run_append]
      exact ⟨(q, []), hru, hrw⟩
  have hRempty_eq : ∀ u v : NonCall, Rempty u = Rempty v →
      Quotient.mk (rcosetSetoid S) (proj X u.1) = Quotient.mk (rcosetSetoid S) (proj X v.1) := by
    intro u v hR
    apply Quotient.sound
    show proj X v.1 * (proj X u.1)⁻¹ ∈ leftStab S
    intro g
    obtain ⟨w, hw⟩ := proj_surjective hgen ((proj X u.1)⁻¹ * g)
    have hiff : u.1 ++ w ∈ M.accepts ↔ v.1 ++ w ∈ M.accepts := by
      rw [hmem_iff u w, hmem_iff v w, hR]
    rw [hacc, mem_preimage_iff, mem_preimage_iff, proj_append, proj_append, hw,
      mul_inv_cancel_left] at hiff
    simpa [mul_assoc] using hiff.symm
  let C : Set (RCoset S) :=
    Set.range (fun u : NonCall => Quotient.mk (rcosetSetoid S) (proj X u.1))
  have hC_fin : C.Finite := by
    have hsub : ∀ c : C, ∃ u : NonCall, Quotient.mk (rcosetSetoid S) (proj X u.1) = c.1 :=
      fun c => c.2
    choose f hf using hsub
    have hinj : Function.Injective (fun c : C => Rempty (f c)) := by
      intro c₁ c₂ heq
      apply Subtype.ext
      rw [← hf c₁, ← hf c₂]
      exact hRempty_eq (f c₁) (f c₂) heq
    exact Set.finite_coe_iff.1 (Finite.of_injective _ hinj)
  have hC_step : ∀ a : X × Bool, M.kind a ≠ .call →
      ∀ c ∈ C, rcosetMulRight S (letterVal a) c ∈ C := by
    rintro a ha _ ⟨u, rfl⟩
    refine ⟨⟨u.1 ++ [a], ?_⟩, ?_⟩
    · intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact u.2 b hb
      · exact ha
    · simp [rcosetMulRight_mk, proj_append, proj_singleton]
  have hC_step_inv : ∀ a : X × Bool, M.kind a ≠ .call →
      ∀ c ∈ C, rcosetMulRight S (letterVal a)⁻¹ c ∈ C := by
    intro a ha c hc
    have : Finite C := Set.finite_coe_iff.2 hC_fin
    let fC : C → C := fun y => ⟨rcosetMulRight S (letterVal a) y.1, hC_step a ha y.1 y.2⟩
    have hfC_inj : Function.Injective fC := by
      intro y₁ y₂ heq
      apply Subtype.ext
      exact rcosetMulRight_injective S (letterVal a) (congrArg Subtype.val heq)
    obtain ⟨⟨c', hc'⟩, heq⟩ := Finite.surjective_of_injective hfC_inj ⟨c, hc⟩
    have heq' : rcosetMulRight S (letterVal a) c' = c := congrArg Subtype.val heq
    have hinv : rcosetMulRight S (letterVal a)⁻¹ c = c' := by
      rw [← heq', rcosetMulRight_comp, mul_inv_cancel, rcosetMulRight_one]
    rw [hinv]
    exact hc'
  let K : Subgroup G :=
    { carrier := {g : G | (∀ c ∈ C, rcosetMulRight S g c ∈ C) ∧
        (∀ c ∈ C, rcosetMulRight S g⁻¹ c ∈ C)}
      one_mem' := ⟨fun c hc => by simpa [rcosetMulRight_one] using hc,
        fun c hc => by simpa [rcosetMulRight_one] using hc⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
        refine ⟨fun c hc => ?_, fun c hc => ?_⟩
        · rw [← rcosetMulRight_comp]
          exact h₂ _ (h₁ c hc)
        · rw [mul_inv_rev, ← rcosetMulRight_comp]
          exact h₁' _ (h₂' c hc)
      inv_mem' := by
        rintro g ⟨h₁, h₂⟩
        exact ⟨h₂, by simpa using h₁⟩ }
  have hXK : X ⊆ (K : Set G) := by
    intro x hx
    by_cases ht : M.kind (⟨x, hx⟩, true) = .call
    · have hf : M.kind (⟨x, hx⟩, false) ≠ .call := fun hf => hno ⟨x, hx⟩ ⟨ht, hf⟩
      refine ⟨?_, ?_⟩
      · intro c hc
        simpa [letterVal] using hC_step_inv (⟨x, hx⟩, false) hf c hc
      · intro c hc
        simpa [letterVal] using hC_step (⟨x, hx⟩, false) hf c hc
    · refine ⟨?_, ?_⟩
      · intro c hc
        simpa [letterVal] using hC_step (⟨x, hx⟩, true) ht c hc
      · intro c hc
        simpa [letterVal] using hC_step_inv (⟨x, hx⟩, true) ht c hc
  have hKtop : K = ⊤ := eq_top_iff.2 (hgen ▸ (Subgroup.closure_le K).2 hXK)
  have h1C : Quotient.mk (rcosetSetoid S) 1 ∈ C := ⟨⟨[], by simp⟩, by simp [proj_nil]⟩
  have hC_univ : C = Set.univ := by
    ext c
    simp only [Set.mem_univ, iff_true]
    induction c using Quotient.ind with
    | _ g =>
      have hg : g ∈ K := hKtop ▸ Subgroup.mem_top g
      simpa [rcosetMulRight_mk] using hg.1 _ h1C
  rw [hC_univ] at hC_fin
  exact Set.finite_univ_iff.1 hC_fin

/-- Core finiteness lemma: if `preimage X S` is a VPL over any generating set `X` (not
necessarily finite), then the right-coset space `RCoset S` of its left stabilizer is finite. -/
private lemma finite_rcoset_of_isVPL {X S : Set G} (hgen : Subgroup.closure X = ⊤)
    (h : (preimage X S).IsVPL) : Finite (RCoset S) := by
  obtain ⟨_, _, _, _, _, M, _, hacc⟩ := h
  by_cases hboth : ∃ x : X, M.kind (x, true) = .call ∧ M.kind (x, false) = .call
  · obtain ⟨x, ht, hf⟩ := hboth
    exact finite_rcoset_of_both_call hgen M hacc x ht hf
  · push Not at hboth
    exact finite_rcoset_of_no_both_call hgen M hacc (fun x hx => hboth x hx.1 hx.2)

end ProofHelpers

public section

variable {G : Type*} [Group G]

/-- Universal proof of Conjecture 1 (Ciobanu–Turaev, 2026), without requiring `X.Finite`. -/
theorem isRegular_preimage_of_isVPL_unrestricted (X : Set G)
    (hgen : Subgroup.closure X = ⊤) (S : Set G) (h : (preimage X S).IsVPL) :
    (preimage X S).IsRegular := by
  have : Finite (RCoset S) := finite_rcoset_of_isVPL hgen h
  exact isRegular_of_finite_rcoset X S

/-- **Conjecture 1 (Ciobanu–Turaev, 2026).** -/
theorem isRegular_preimage_of_isVPL (X : Set G) (_hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (S : Set G) (h : (preimage X S).IsVPL) :
    (preimage X S).IsRegular :=
  isRegular_preimage_of_isVPL_unrestricted X hgen S h

/-- **Theorem 2 (Ciobanu–Turaev, 2026)** as an immediate corollary of Conjecture 1. -/
theorem isRegular_preimage_of_isVPLOver_of_not_isSymmetric (X : Set G) (_hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) (_hkind : ¬IsSymmetric kind)
    (S : Set G) (h : (preimage X S).IsVPLOver kind) : (preimage X S).IsRegular :=
  isRegular_preimage_of_isVPL_unrestricted X hgen S ⟨kind, h⟩

/-- **Theorem 1 (Ciobanu–Turaev, 2026):** if `π⁻¹({1})` is a VPL, then `G` is finite. -/
theorem finite_of_isVPL_preimage_one (X : Set G) (_hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (h : (preimage X {1}).IsVPL) : Finite G := by
  have hfin : Finite (RCoset ({1} : Set G)) := finite_rcoset_of_isVPL hgen h
  have hinj : Function.Injective (Quotient.mk (rcosetSetoid ({1} : Set G))) := by
    intro g₁ g₂ hq
    have hmem : g₂ * g₁⁻¹ ∈ leftStab ({1} : Set G) := Quotient.exact hq
    have h1 := (hmem 1).2 (Set.mem_singleton 1)
    simp only [mul_one, Set.mem_singleton_iff] at h1
    exact (mul_inv_eq_one.1 h1).symm
  exact Finite.of_injective _ hinj

end

end VisiblyPushdownGroups
