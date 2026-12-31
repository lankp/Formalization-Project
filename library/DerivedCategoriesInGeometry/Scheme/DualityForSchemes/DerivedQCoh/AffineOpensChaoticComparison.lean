/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensChaoticComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineOpensDerivedComparison
public import Preliminaries.Categories.Abelian.RightDerivedTransport
public import Preliminaries.Categories.Abelian.SerreClass.WeakInverseImage
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.CoarseningDerivedEquivalence
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.TruncationTowerInput
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
import Preliminaries.Tags.StacksAttribute

/-!
# The chaotic topology on the affine opens of a scheme

Let `X` be a scheme.  [Stacks, Tag 0GZZ] compares four derived categories of `X`, among them, as
items (3) and (4), those of the complexes with quasi-coherent cohomology on the affine opens of `X`,
for the Zariski and for the chaotic topology.  This file gives the equivalence of (3) and (4), from
[Stacks, Tag 07A8] for the change of topology `ε`.

## Main definitions

* `AlgebraicGeometry.Scheme.affineOpensModuleCohomologyIso`: the cohomology of a sheaf of modules
  over an affine open is that of its restriction to the affine opens.
* `AlgebraicGeometry.Scheme.affineOpensChaoticQuasicoherentDerivedCategory`: the category (4).
* `AlgebraicGeometry.Scheme.affineOpensChaoticDerivedEquivalence`: the equivalence of (3) and (4).
* `AlgebraicGeometry.Scheme.quasicoherentDerivedAffineChaoticEquivalenceOfIsQuasicoherent`: the
  equivalence of (1) and (4).

## Main results

* `AlgebraicGeometry.Scheme.isZero_moduleCohomology_affineZariskiRingedSite`: Serre vanishing on the
  affine opens with the Zariski topology.
* `AlgebraicGeometry.Scheme.isWeakSerreClass_isQuasicoherentOnSite_affineZariski`: the
  quasi-coherent modules there form a weak Serre subcategory.

## Implementation notes

The category (4) is cut out by the image `ε_*A` of the class `A` of quasi-coherent modules, as in
[Stacks, Tag 07A8].

## References

* [Stacks Project, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks Project, Tag 07A8](https://stacks.math.columbia.edu/tag/07A8)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 0754](https://stacks.math.columbia.edu/tag/0754)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-! ### Cohomology over an affine open is computed on the affine site -/

/-- **Restriction to the affine opens does not change cohomology over an affine open** `U`: the
cohomology over `U` of a sheaf of `𝒪_X`-modules is that of its restriction to the affine opens. -/
def Scheme.affineOpensModuleCohomologyIso (U : X.affineOpens) (p : ℕ)
    (M : SheafOfModules.{u} X.ringCatSheaf) :
    DCAG.Cohomology.moduleCohomology X.ringCatSheaf (U : X.Opens) p M ≅
      DCAG.Cohomology.moduleCohomology
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O) U p
        (X.affineOpensModuleRestriction.obj M) :=
  have := X.isEquivalence_affineOpensModuleRestriction
  (X.affineOpensModuleRestriction.compRightDerivedIso
    (SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)
      (.op U)) p).app M

/-! ### Serre vanishing on the affine site -/

/-- **Quasi-coherence on the affine opens.**  A sheaf of modules on the affine opens with the
Zariski topology is quasi-coherent if and only if the corresponding sheaf of `𝒪_X`-modules is. -/
theorem Scheme.isQuasicoherentOnSite_affineZariski_iff
    (N : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)) :
    SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O) N ↔
      SheafOfModules.isQuasicoherentOnSite.{u, u, u, u} X.ringCatSheaf
        (X.affineOpensModuleRestrictionEquivalence.inverse.obj N) := by
  have hiso : X.affineOpensModuleRestriction.obj
      (X.affineOpensModuleRestrictionEquivalence.inverse.obj N) ≅ N :=
    X.affineOpensModuleRestrictionEquivalence.counitIso.app N
  have hcl : (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf
      X.affineZariskiRingedSite.O)).IsClosedUnderIsomorphisms := inferInstance
  exact ⟨fun h ↦ (X.isQuasicoherentOnSite_affineOpensModuleRestriction_iff _).1
      (hcl.of_iso hiso.symm h),
    fun h ↦ hcl.of_iso hiso
      ((X.isQuasicoherentOnSite_affineOpensModuleRestriction_iff _).2 h)⟩

/-- **Serre vanishing on the affine opens of a scheme with the Zariski topology**: the cohomology in
positive degree of a quasi-coherent module over an object `U` vanishes.  See also
[Stacks, Tag 01XB]. -/
theorem Scheme.isZero_moduleCohomology_affineZariskiRingedSite
    (F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O))
    (hF : SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O) F)
    (U : X.affineOpens) (p : ℕ) (hp : 0 < p) :
    IsZero (DCAG.Cohomology.moduleCohomology
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O) U p F) := by
  have hiso : X.affineOpensModuleRestriction.obj
      (X.affineOpensModuleRestrictionEquivalence.inverse.obj F) ≅ F :=
    X.affineOpensModuleRestrictionEquivalence.counitIso.app F
  have hM := (X.isQuasicoherentOnSite_affineZariski_iff F).1 hF
  have hMq : SheafOfModules.isQuasicoherent X.ringCatSheaf
      (X.affineOpensModuleRestrictionEquivalence.inverse.obj F) :=
    X.isQuasicoherent_eq_isQuasicoherentOnSite_ringCatSheaf ▸ hM
  have h01XB := DCAG.Cohomology.isZero_moduleCohomology_of_isAffineOpen X
    (X.affineOpensModuleRestrictionEquivalence.inverse.obj F) hMq (U : X.Opens) U.2 p hp
  have h2 := h01XB.of_iso
    (X.affineOpensModuleCohomologyIso U p
      (X.affineOpensModuleRestrictionEquivalence.inverse.obj F)).symm
  exact h2.of_iso (((SheafOfModules.evaluation
    (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O) (.op U)).rightDerived
      p).mapIso hiso.symm)

/-! ### The quasi-coherent modules on the affine site form a weak Serre subcategory -/

/-- **The quasi-coherent modules on the affine opens of a scheme with the Zariski topology form a
weak Serre subcategory** ([Stacks, Tag 0754]).  See also [Stacks, Tag 01LA]. -/
instance Scheme.isWeakSerreClass_isQuasicoherentOnSite_affineZariski :
    (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)).IsWeakSerreClass :=
  have : (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u} X.ringCatSheaf).IsWeakSerreClass :=
    X.isQuasicoherent_eq_isQuasicoherentOnSite_ringCatSheaf ▸
      (inferInstance : (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsWeakSerreClass)
  CategoryTheory.ObjectProperty.isWeakSerreClass_of_iff
    (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u} X.ringCatSheaf)
    X.affineOpensModuleRestrictionEquivalence.inverse
    (X.isQuasicoherentOnSite_affineZariski_iff)

/-! ### The comparison (3) ≃ (4) of [Stacks, Tag 0GZZ] -/

section Chaotic

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The category (4) of [Stacks, Tag 0GZZ] for a scheme**: the full subcategory of the derived
category of modules on the affine opens with the chaotic topology whose cohomology lies in the image
`ε_*A`, for `A` the quasi-coherent modules for the Zariski topology. -/
abbrev Scheme.affineOpensChaoticQuasicoherentDerivedCategory :=
  (DerivedCategoryB.derivedCategoryB
    (DCAG.Cohomology.CompareTopologies.imageOfLE
      (bot_le : (⊥ : GrothendieckTopology X.affineZariskiRingedSite.C) ≤
        X.affineZariskiRingedSite.J)
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)
      (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)))).FullSubcategory

/-- **The equivalence of the categories (4) and (3) of [Stacks, Tag 0GZZ] for a scheme**: the
derived pullback `Lε^*` and the derived pushforward `Rε_*` of the change of topology are inverse
equivalences. It is [Stacks, Tag 07A8] for the quasi-coherent modules. -/
def Scheme.affineOpensChaoticDerivedEquivalence :
    X.affineOpensChaoticQuasicoherentDerivedCategory ≌
      X.affineOpensQuasicoherentDerivedCategory :=
  DCAG.Cohomology.CompareTopologies.derivedPullbackEquivalenceImageOfBot
    X.affineZariskiRingedSite
    (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O))
    fun U p hp F hF ↦ X.isZero_moduleCohomology_affineZariskiRingedSite F hF U p hp

/-- **The equivalence of the categories (1) and (4) of [Stacks, Tag 0GZZ] for a scheme**, with
Mathlib's quasi-coherence in (1). -/
def Scheme.quasicoherentDerivedAffineChaoticEquivalenceOfIsQuasicoherent :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory ≌
      X.affineOpensChaoticQuasicoherentDerivedCategory :=
  X.quasicoherentDerivedAffineOpensEquivalenceOfIsQuasicoherent.trans
    X.affineOpensChaoticDerivedEquivalence.symm

end Chaotic

end AlgebraicGeometry

end
