/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedQuasicoherentDerived
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforward
public import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory

/-!
# The definitions of weak approximability for algebraic spaces

The vocabulary of the statements of [LP26] on algebraic spaces: the definitions those statements
mention, and nothing else.  Their API is in the files of `FourierMukai/WeakApproximability/`, which
import this one.

## Main definitions

* `FourierMukai.WeakApproximability.IsCoherent`: coherence of a weakly approximable triangulated
  category (Section 2, after Definition 2.1).
* `FourierMukai.WeakApproximability.SatisfiesWA`,
  `FourierMukai.WeakApproximability.SatisfiesStandardWA`: W.A. and standard W.A. of an algebraic
  space (Definition 5.3).

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.WeakApproximability

section Coherence

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (C) in
/-- **Coherence** (LP26 §2.1.5, `sec:prelim_weak_approx`, after Definition 2.1; CHNS, Definition
10.1.1), for a coproduct universe `w`: `C` is weakly approximable and, for any `t`-structure `t` in
the preferred equivalence class, there is an integer `N > 0` such that every `Y ∈ 𝒯^-_c` admits a
distinguished triangle `X → Y → Z → X[1]` with `X ∈ 𝒯^-_c ∩ 𝒯^{≤ N}` and `Z ∈ 𝒯^b_c ∩ 𝒯^{≥ 0}`
(for `t`, the compact objects being `IsCompactObject.{w}`). -/
def IsCoherent : Prop :=
  IsWeaklyApproximable.{w} C ∧
    ∀ t : TStructure C, InPreferredClass.{w} t →
      ∃ N : ℤ, 0 < N ∧ ∀ Y : C, minusC t (fun D ↦ IsCompactObject.{w} D) Y →
        ∃ (X Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang C ∧
            minusC t (fun D ↦ IsCompactObject.{w} D) X ∧ t.le N X ∧
            boundedC t (fun D ↦ IsCompactObject.{w} D) Z ∧ t.ge 0 Z

end Coherence

section AlgebraicSpace

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (X : AlgebraicSpaces B S hS)

/-- **Definition 5.3** (`def:wa_spaces`), W.A.: `D_{qc,T}(X)` is weakly approximable, for direct
sums indexed by `Type u` (`IsWeaklyApproximable.{u}`), for every closed `T ⊆ |X|` with
quasi-compact complement.  [LP26] defines it for `X` quasi-compact quasi-separated; the predicate
makes sense for every `X`.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  We say that $X$
satisfies W.A. if $D_{\operatorname{qc},S}(X)$ is weakly approximable for every closed subset
$S\subseteq |X|$ with quasi-compact complement. -/
@[paper LP26 "def:wa_spaces" "(W.A.)"]
def SatisfiesWA : Prop :=
  ∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
    IsWeaklyApproximable.{u} (quasicoherentDerivedSupportedOn X T).FullSubcategory

/-- **Definition 5.3** (`def:wa_spaces`), standard W.A.: for every closed `T ⊆ |X|` with
quasi-compact complement there are weak approximation data `(G, D^{≤ 0}_{qc,T}(X), A)` whose
`t`-structure is the standard one: its aisles are the `D^{≤ n}_{qc,T}(X)`, the objects `E` with
`H^i(E) = 0` for `i > n`, and its coaisles the `D^{≥ n}_{qc,T}(X)`, the objects `E` with
`H^i(E) = 0` for `i < n`.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. [...] We say $X$
satisfies standard W.A. if for every closed subset $S\subseteq |X|$ with quasi-compact complement,
there exists weak approximation data $(G,D^{\leq 0}_{\operatorname{qc},S}(X),A)$. -/
@[paper LP26 "def:wa_spaces" "(standard W.A.)"]
def SatisfiesStandardWA : Prop :=
  ∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
    ∃ W : WeakApproximationData.{u}
        (quasicoherentDerivedSupportedOn X T).FullSubcategory,
      (∀ n E, W.t.le n E ↔ E.obj.obj.IsLE n) ∧ ∀ n E, W.t.ge n E ↔ E.obj.obj.IsGE n

end AlgebraicSpace

end FourierMukai.WeakApproximability
