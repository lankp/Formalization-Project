/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectIsCompactCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChangeIsIso

/-!
# Base change on the derived categories with quasi-coherent cohomology

The comparison isomorphisms of derived direct images and pullbacks on $D_{qc}$, along
quasi-compact and quasi-separated morphisms.

## Main definitions

* `DCAG.Duality.pushforwardCompIso`: $\mathbf{R}(gf)_* \cong \mathbf{R}g_*\mathbf{R}f_*$.
* `DCAG.Duality.torIndependentBaseChangeIso`: base change along a Cartesian and Tor-independent
  square.

## Main results

* `DCAG.Duality.isZero_pullback_pushforward_of_disjoint`: the pullback of a direct image vanishes
  along a morphism with a disjoint image.

## References

* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.Duality

open DerivedPushforward

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward

/-- The derived direct image under a composition. -/
def pushforwardCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [CompactSpace Y]
    [CompactSpace Z] [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g] :
    Rp f ⋙ Rp g ≅ Rp (f ≫ g) :=
  quasiCoherentDerivedPushforwardCompIso f g (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)

/-- The derived direct images under equal morphisms are isomorphic. -/
def pushforwardCongr {X Y : Scheme.{u}} [CompactSpace Y] {f g : X ⟶ Y} (h : f = g) [QuasiCompact f]
    [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g] : Rp f ≅ Rp g :=
  quasiCoherentDerivedPushforwardCongr h (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)

/-- The derived direct images around a commutative square. -/
def pushforwardSquareIso {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'}
    {g' : X' ⟶ X} (w : g' ≫ f = f' ≫ g) [CompactSpace X] [CompactSpace S] [CompactSpace S']
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g] [QuasiCompact f']
    [QuasiSeparated f'] [QuasiCompact g'] [QuasiSeparated g'] :
    Rp g' ⋙ Rp f ≅ Rp f' ⋙ Rp g :=
  pushforwardCompIso g' f ≪≫ pushforwardCongr w ≪≫ (pushforwardCompIso f' g).symm

/-- The derived pullbacks around a commutative square. -/
def pullbackSquareIso {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'}
    {g' : X' ⟶ X} (w : g' ≫ f = f' ≫ g) : Lp f ⋙ Lp g' ≅ Lp g ⋙ Lp f' :=
  quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr w ≪≫
    (quasiCoherentDerivedPullbackCompIso f' g).symm

section BaseChange

variable {X X' S S' : Scheme.{u}} [CompactSpace X] [CompactSpace S] [CompactSpace S'] {f : X ⟶ S}
  {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
  (sq : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g]
  [QuasiSeparated g] [QuasiCompact f'] [QuasiSeparated f'] [QuasiCompact g'] [QuasiSeparated g']

/-- **Tor-independent base change** ([Stacks, Tag 08IB]) on the complexes with quasi-coherent
cohomology. -/
def torIndependentBaseChangeIso (h : TorIndependent f g) : Rp f ⋙ Lp g ≅ Lp g' ⋙ Rp f' :=
  @asIso _ _ _ _ _ (isIso_quasiCoherentDerivedBaseChange_natTrans
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g) sq h)

end BaseChange

/-- The derived pullback of a derived direct image is zero if the two morphisms have disjoint
images. -/
theorem isZero_pullback_pushforward_of_disjoint {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    [CompactSpace X] [CompactSpace S] [CompactSpace S']
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (h : ∀ x y, f x ≠ g y) (K : quasiCoherentDerivedCategory X) :
    IsZero ((Lp g).obj ((Rp f).obj K)) := by
  let e := (torIndependentBaseChangeIso (IsPullback.of_hasPullback f g)
    fun x y hxy ↦ (h x y hxy).elim).app K
  have : IsEmpty ↑(pullback f g) := ⟨fun z ↦ h (pullback.fst f g z) (pullback.snd f g z) (by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition])⟩
  exact ((Rp (pullback.snd f g)).map_isZero (PerfectCompact.isZero_of_isEmpty _)).of_iso e

end DCAG.Duality
