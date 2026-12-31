/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensChaoticPresheafBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.WeakGeneration
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticComparison
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
public import SchemeTheory.PropertiesOfSchemes.CartesianQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentCartesian
import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-coherent cohomology on the affine opens with the chaotic topology

Item (4) of [Stacks, Tag 0GZZ] is the category of complexes of modules with quasi-coherent
cohomology on the affine opens of a scheme `X` with the chaotic topology. For this topology every
presheaf is a sheaf, so the modules can be taken as sheaves or as presheaves of modules. The two
derived categories are equivalent, and the equivalence matches the objects with quasi-coherent
cohomology.

## Main definitions

* `AlgebraicGeometry.Scheme.affineChaoticSheafPresheafEquivalence` — on the chaotic site a
  sheaf of modules is a presheaf of modules; this is
  `DCAG.ModulesOnACategory.chaoticSheafPresheafEquivalence` at the affine site of a scheme.
* `AlgebraicGeometry.Scheme.affineChaoticDerivedSheafPresheafEquivalence` — the induced
  equivalence of the two ambient unbounded derived categories.
* `AlgebraicGeometry.Scheme.affineChaoticQcohCohomologyEquivalence` — the
  complexes of sheaves and of presheaves with quasi-coherent cohomology form equivalent categories.

## Main results

* `AlgebraicGeometry.Scheme.qcohCohomologyProperty_affineChaotic_iff` — an object of
  `D(X_affine, 𝒪)` read as sheaves has all of its cohomology sheaves quasi-coherent if and only
  if its image read as presheaves does.
* `AlgebraicGeometry.Scheme.quasicoherentDerivedAffineChaoticEquivalenceLocallySmall` — the
  equivalence of `D_QCoh(𝒪_X)` with the complexes on the chaotic site whose cohomology sheaves are
  isomorphic to `ε_* M` with `M` quasi-coherent, for the locally small derived categories.
* `AlgebraicGeometry.Scheme.isIso_canonicalMap_affineChaotic_of_isQuasicoherent` and
  `AlgebraicGeometry.Scheme.imageOfLE_le_isQuasicoherentOnSite_affineChaotic` — the image under
  `ε_*` of a quasi-coherent module on the affine Zariski site is quasi-coherent for the chaotic
  topology.

## References

* [Stacks, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks, Tag 0GZN](https://stacks.math.columbia.edu/tag/0GZN)
* [Stacks, Tag 0GZX](https://stacks.math.columbia.edu/tag/0GZX)
* [Stacks, Tag 07A8](https://stacks.math.columbia.edu/tag/07A8)
* [Stacks, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.CartesianQuasicoherent
open scoped DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-! ### Sheaves for the chaotic topology are presheaves -/

/-- On the chaotic affine site of a scheme, sheaves of modules are presheaves of modules. The
topology is `⊥`, for which every presheaf is a sheaf, so the forgetful functor is an
equivalence. -/
def Scheme.affineChaoticSheafPresheafEquivalence :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O) ≌
      _root_.PresheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj :=
  DCAG.ModulesOnACategory.chaoticSheafPresheafEquivalence _

/-- The equivalence `AlgebraicGeometry.Scheme.affineChaoticSheafPresheafEquivalence` is additive. -/
instance Scheme.additive_affineChaoticSheafPresheafEquivalence_functor :
    X.affineChaoticSheafPresheafEquivalence.functor.Additive :=
  ⟨rfl⟩

/-- For the chaotic topology on the affine opens the derived category of sheaves of modules is
equivalent to that of presheaves of modules. -/
def Scheme.affineChaoticDerivedSheafPresheafEquivalence :
    DerivedCategory
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O)) ≌
      DCAG.ModulesOnACategory.QuasiCoherentEquivalence.DMod.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj :=
  CategoryTheory.Equivalence.mapDerivedCategory X.affineChaoticSheafPresheafEquivalence

/-- Quasi-coherence on the chaotic affine site of the sheaf corresponding to a presheaf of modules
is invariant under isomorphism of presheaves. -/
private theorem isQuasicoherentOnSite_inverse_iff_of_iso
    {A B : _root_.PresheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj} (e : A ≅ B) :
    SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O)
        (X.affineChaoticSheafPresheafEquivalence.inverse.obj A) ↔
      SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O)
        (X.affineChaoticSheafPresheafEquivalence.inverse.obj B) :=
  ObjectProperty.prop_iff_of_iso _ (X.affineChaoticSheafPresheafEquivalence.inverse.mapIso e)

open DCAG.ModulesOnACategory.QuasiCoherentCohomology in
/-- Quasi-coherent cohomology on the chaotic affine site means the same thing on sheaves and on
presheaves. A complex of sheaves of modules for the chaotic topology has quasi-coherent
cohomology in every degree if and only if the corresponding complex of presheaves of modules
satisfies `DCAG.ModulesOnACategory.QuasiCoherentCohomology.qcohCohomologyProperty`. -/
theorem Scheme.qcohCohomologyProperty_affineChaotic_iff
    (K : DerivedCategory
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O))) :
    qcohCohomologyProperty.{u} X.affineChaoticRingedSite
        (X.affineChaoticDerivedSheafPresheafEquivalence.functor.obj K) ↔
      DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O)) K := by
  have hcomp := fun n : ℤ ↦
    (CategoryTheory.Functor.mapDerivedCategoryHomologyIso
      X.affineChaoticSheafPresheafEquivalence.functor n).app K
  exact forall_congr' fun n ↦
    ⟨fun ⟨_, hQC⟩ ↦ ObjectProperty.prop_of_iso _
        (X.affineChaoticSheafPresheafEquivalence.unitIso.symm.app _)
        ((isQuasicoherentOnSite_inverse_iff_of_iso X (hcomp n)).1 hQC),
      fun h ↦ ⟨Presheaf.isSheaf_bot _, (isQuasicoherentOnSite_inverse_iff_of_iso X (hcomp n)).2
        (ObjectProperty.prop_of_iso _ (X.affineChaoticSheafPresheafEquivalence.unitIso.app _) h)⟩⟩

/-- On the affine opens with the chaotic topology, the full subcategory of the derived category of
sheaves of modules on the complexes with quasi-coherent cohomology is equivalent to the
corresponding full subcategory for presheaves of modules. Both are item (4) of [Stacks, Tag 0GZZ].
-/
def Scheme.affineChaoticQcohCohomologyEquivalence :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O))).FullSubcategory ≌
      (DCAG.ModulesOnACategory.QuasiCoherentCohomology.qcohCohomologyProperty.{u}
        X.affineChaoticRingedSite).FullSubcategory :=
  haveI : (DCAG.ModulesOnACategory.QuasiCoherentCohomology.qcohCohomologyProperty.{u}
      X.affineChaoticRingedSite).IsClosedUnderIsomorphisms :=
    ⟨fun {_ _} e hK n ↦ by
      obtain ⟨_, hQC⟩ := hK n
      refine ⟨Presheaf.isSheaf_bot _, ?_⟩
      exact (inferInstance : (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf
          X.affineChaoticRingedSite.O)).IsClosedUnderIsomorphisms).of_iso
        (X.affineChaoticSheafPresheafEquivalence.inverse.mapIso
          ((DerivedCategory.homologyFunctor _ n).mapIso e)) hQC⟩
  X.affineChaoticDerivedSheafPresheafEquivalence.congrFullSubcategory
    (funext fun K ↦ propext (X.qcohCohomologyProperty_affineChaotic_iff K))

/-! ### The equivalence for the locally small derived categories -/

/-- The equivalence between `D_QCoh(𝒪_X)` and the full subcategory of `D(X_affine, 𝒪)` of the
complexes whose cohomology sheaves are isomorphic to `ε_* M` with `M` quasi-coherent on
`(X_{affine, Zar}, 𝒪)`, for the locally small derived categories. It is (1) ≃ (4) of
[Stacks, Tag 0GZZ] once this class is identified with the quasi-coherent modules on
`(X_affine, 𝒪)`. -/
def Scheme.quasicoherentDerivedAffineChaoticEquivalenceLocallySmall :
    DCAG.Duality.quasiCoherentDerivedCategory X ≌
      (DerivedCategoryB.derivedCategoryB
        (DCAG.Cohomology.CompareTopologies.imageOfLE
          (bot_le : (⊥ : GrothendieckTopology X.affineZariskiRingedSite.C) ≤
            X.affineZariskiRingedSite.J)
          (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)
          (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
            (DCAG.SheafOfModules.Tensor.ringSheaf
              X.affineZariskiRingedSite.O)))).FullSubcategory :=
  (DCAG.DerivedModel.derivedCategoryBModelEquiv
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      (SheafOfModules.hasDerivedCategory _) (HasDerivedCategory.standard _)).trans
    (X.quasicoherentDerivedAffineChaoticEquivalenceOfIsQuasicoherent.trans
      (DCAG.DerivedModel.derivedCategoryBModelEquiv _
        (HasDerivedCategory.standard _) (SheafOfModules.hasDerivedCategory _)))

/-! ### Quasi-coherent modules for the two topologies -/

/-- A quasi-coherent module on the affine site of a scheme is cartesian: for a quasi-coherent
`𝒪_X`-module `M'` and a morphism `U ⟶ V` of affine opens the base-change map of `M'` is an
isomorphism. -/
theorem Scheme.isIso_canonicalMap_affineChaotic_of_isQuasicoherent
    (M' : SheafOfModules.{u} X.ringCatSheaf)
    (hM' : SheafOfModules.isQuasicoherent X.ringCatSheaf M')
    {U V : X.affineOpens} (f : U ⟶ V) :
    IsIso (DCAG.SheafOfModules.canonicalMap X.affineChaoticRingedSite
      ((_root_.SheafOfModules.ofLE
        (bot_le : (⊥ : GrothendieckTopology X.affineZariskiRingedSite.C) ≤
          X.affineZariskiRingedSite.J)
          (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)).obj
        (X.affineOpensModuleRestriction.obj M')) f) := by
  have : M'.IsQuasicoherent := hM'
  have hle : (U : X.Opens) ≤ (V : X.Opens) := leOfHom f
  exact isIso_restrictionBaseChange_of_isQuasicoherent M' U.2 V.2 hle

/-- The image under `ε_*` of a quasi-coherent module on `(X_{affine, Zar}, 𝒪)` is quasi-coherent for
the chaotic topology. -/
theorem Scheme.imageOfLE_le_isQuasicoherentOnSite_affineChaotic :
    DCAG.Cohomology.CompareTopologies.imageOfLE
        (bot_le : (⊥ : GrothendieckTopology X.affineZariskiRingedSite.C) ≤
          X.affineZariskiRingedSite.J)
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)
        (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)) ≤
      SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O) := by
  rintro N ⟨M, hM, ⟨eN⟩⟩
  have hiso : X.affineOpensModuleRestriction.obj
      (X.affineOpensModuleRestrictionEquivalence.inverse.obj M) ≅ M :=
    X.affineOpensModuleRestrictionEquivalence.counitIso.app M
  have hres : SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)
      (X.affineOpensModuleRestriction.obj
        (X.affineOpensModuleRestrictionEquivalence.inverse.obj M)) :=
    ObjectProperty.prop_of_iso _ hiso.symm hM
  have hM'q : SheafOfModules.isQuasicoherent X.ringCatSheaf
      (X.affineOpensModuleRestrictionEquivalence.inverse.obj M) :=
    X.isQuasicoherent_eq_isQuasicoherentOnSite_ringCatSheaf ▸
      (X.isQuasicoherentOnSite_affineOpensModuleRestriction_iff _).1 hres
  have hqc : ((SheafOfModules.ofLE
      (bot_le : (⊥ : GrothendieckTopology X.affineZariskiRingedSite.C) ≤
        X.affineZariskiRingedSite.J)
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)).obj
        (X.affineOpensModuleRestriction.obj
          (X.affineOpensModuleRestrictionEquivalence.inverse.obj M))).IsQuasicoherentOnSite :=
    (DCAG.SheafOfModules.isQuasicoherent_iff_canonicalMap_isIso X.affineChaoticRingedSite
      _ rfl).2 fun {_ _} f ↦
        X.isIso_canonicalMap_affineChaotic_of_isQuasicoherent _ hM'q f
  exact (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O)).prop_of_iso
    (((SheafOfModules.ofLE _ _).mapIso hiso).trans eN) hqc

end AlgebraicGeometry
