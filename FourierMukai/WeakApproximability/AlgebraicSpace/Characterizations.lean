/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.AlgebraicSpace.Defs

/-!
# Characterizing lemmas for weak approximability of algebraic spaces

Lemmas on the definitions of `FourierMukai/WeakApproximability/AlgebraicSpace/Defs.lean`: the
conditions that define W.A. and standard W.A., and the weak approximability of a coherent category.
Other files use them, and not the bodies of the definitions.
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

/-- A coherent category is weakly approximable. -/
theorem IsCoherent.isWeaklyApproximable (h : IsCoherent.{w} C) : IsWeaklyApproximable.{w} C :=
  h.1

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

/-- `X` satisfies W.A. if and only if `D_{qc,T}(X)` is weakly approximable for every closed `T` with
quasi-compact complement. -/
theorem satisfiesWA_iff :
    SatisfiesWA X ↔ ∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
      IsWeaklyApproximable.{u} (quasicoherentDerivedSupportedOn X T).FullSubcategory :=
  .rfl

/-- `X` satisfies standard W.A. if and only if for every closed `T` with quasi-compact complement
there are weak approximation data of `D_{qc,T}(X)` whose `t`-structure is the standard one. -/
theorem satisfiesStandardWA_iff_exists :
    SatisfiesStandardWA X ↔
      ∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
        ∃ W : WeakApproximationData.{u} (quasicoherentDerivedSupportedOn X T).FullSubcategory,
          (∀ n E, W.t.le n E ↔ E.obj.obj.IsLE n) ∧ ∀ n E, W.t.ge n E ↔ E.obj.obj.IsGE n :=
  .rfl

end AlgebraicSpace

end FourierMukai.WeakApproximability
