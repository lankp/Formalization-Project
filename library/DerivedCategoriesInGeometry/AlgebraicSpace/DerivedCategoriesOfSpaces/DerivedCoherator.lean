/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedCoherator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineQuasiCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackEquivalenceOfIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisGlueing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.DerivedCategories.AdmissibleSubcategories

/-!
# The coherator `DQ_X` of a quasi-compact quasi-separated algebraic space

Let `X` be a quasi-compact and quasi-separated algebraic space over a scheme `S`.  Stacks 0CR4
asserts that the inclusion `D_QCoh(𝒪_X) ⥤ D(𝒪_X)` has a right adjoint, written `DQ_X` in the
source.  This file proves it by the source's first proof:

* by Stacks 0CQS the right adjoint exists if and only if every object `K` of `D(𝒪_X)` sits in a
  distinguished triangle `E' ⟶ K ⟶ Q ⟶ E'[1]` with `E'` in `D_QCoh(𝒪_X)` and `Q` right orthogonal
  to `D_QCoh(𝒪_X)`, and by Stacks 0CQR such objects form a triangulated subcategory;
* for an étale `j : Y ⟶ W` such that the coherator of `Y` exists and `Rj_*` preserves
  quasi-coherent cohomology, `Rj_*L` is of that form for every `L`: push forward the triangle of
  `L`, and use `Hom(M, Rj_*Q) = Hom(j^*M, Q) = 0` for `M` in `D_QCoh(𝒪_W)` (Stacks 08F4);
* across an elementary distinguished square the three vertices of the Mayer–Vietoris triangle of
  Stacks 08GW are of that form, and so is the object itself;
* the induction principle of Stacks 08GP, from the affine case of
  `StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedCoheratorAffine`, gives the statement for
  `X`.

The quasi-coherence of the derived direct images along the three étale morphisms of a square is
`AlgebraicGeometry.Space.exists_derivedPushforwardQuasicoherentBounded`.

## Main results

All in the namespace `AlgebraicGeometry.Space`.

## References

* [Stacks Project, Tag 0CR4](https://stacks.math.columbia.edu/tag/0CR4)
* [Stacks Project, Tag 0CQS](https://stacks.math.columbia.edu/tag/0CQS)
* [Stacks Project, Tag 0CQR](https://stacks.math.columbia.edu/tag/0CQR)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08F4](https://stacks.math.columbia.edu/tag/08F4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.ObjectProperty
open DCAG.SheafOfModules.Tensor (ringSheaf)
open CategoryTheory.PushforwardMayerVietoris

attribute [local instance 5000] SheafOfModules.instAbelian

universe w u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance] enoughInjectives_modules
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks of presheaves on the big fppf site is deep
/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance hasPullbacks_presheaf_DerivedCoherator :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Limits of cospans of presheaves on the big fppf site, found directly. -/
local instance (priority := high) hasPullback_presheaf_DerivedCoherator
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- An open subspace of an absolutely quasi-separated algebraic space is absolutely
quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_of_isOpenSubspace (hZ : B.Contains (⊤_ Scheme.{u}))
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hFqs : IsAbsolutelyQuasiSeparated B S hS hZ F)
    (U : Subfunctor F) (hU : IsOpenSubspace B S hS U) :
    IsAbsolutelyQuasiSeparated B S hS hZ U.toFunctor := by
  have hmono : Mono U.ι := inferInstance
  have hqsmor : IsQuasiSeparated B S hS U.ι := by
    intro Z hZalg hZqc g
    have hdiag : IsIso (pullback.diagonal U.ι) :=
      (pullback.isIso_diagonal_iff U.ι).2 hmono
    let : IsIso (pullback.diagonal U.ι) := hdiag
    have hfst : IsIso (pullback.fst g (pullback.diagonal U.ι)) := by infer_instance
    exact IsQuasiCompactSpace.of_iso B S hS hZqc
      (asIso (pullback.fst g (pullback.diagonal U.ι))).symm
  exact isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hU.1 hFqs hqsmor

end AlgebraicGeometry.Space

end
