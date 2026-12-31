/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraFibreProductQcoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.Adjunction
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic
public import SchemeTheory.Schemes.RelativeMayerVietoris.Qcoh

/-!
# Fibre products and direct images of quasi-coherent sheaves of algebras

The underlying module of a fibre product `A ×_C B` of sheaves of commutative `𝒪_X`-algebras is the
fibre product of the underlying modules, so `A ×_C B` is quasi-coherent if `A`, `B` and `C` are.

## Main definitions

* `DCAG.AlgebraicGeometry.AlgebraFibreProduct.underlyingModulePushforwardIso`: the underlying module
  of a direct image is the direct image of the underlying module.

## Main results

* `DCAG.AlgebraicGeometry.AlgebraFibreProduct.preservesLimitsOfShape_underlyingModuleFunctor`: the
  functor to the underlying modules preserves fibre products.
* `DCAG.AlgebraicGeometry.AlgebraFibreProduct.isQuasicoherent_fibreProductModules`: a fibre product
  of quasi-coherent modules is quasi-coherent.
* `DCAG.AlgebraicGeometry.AlgebraFibreProduct.isQuasicoherent_algebraPushforward`: the direct image
  of a quasi-coherent sheaf of algebras along a quasi-compact open immersion is quasi-coherent.

## References

* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AffineAlgebraEquivalence DCAG.RelativeSpec
universe u

namespace DCAG.AlgebraicGeometry.AlgebraFibreProduct

/-! ### The underlying module of a fibre product of algebra sheaves -/

/-- The presheaf of abelian groups of a sheaf of commutative rings, as a functor. -/
def ringAbPresheaf (X : Scheme.{u}) :
    TopCat.Sheaf CommRingCat.{u} X.toPresheafedSpace.carrier ⥤
      TopCat.Presheaf AddCommGrpCat.{u} X.toPresheafedSpace.carrier :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})

/-- The functor `ringAbPresheaf` preserves fibre products. -/
instance preservesLimitsOfShape_ringAbPresheaf (X : Scheme.{u}) :
    PreservesLimitsOfShape WalkingCospan (ringAbPresheaf X) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (sheafToPresheaf (Opens.grothendieckTopology X) CommRingCat.{u} ⋙
      (Functor.whiskeringRight _ _ _).obj
        (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})))

/-- The presheaf of abelian groups of a sheaf of commutative `𝒪_X`-algebras, as a functor. -/
def algebraAbPresheaf (X : Scheme.{u}) :
    AlgebraSheaf X ⥤ TopCat.Presheaf AddCommGrpCat.{u} X.toPresheafedSpace.carrier :=
  Under.forget X.sheaf ⋙ ringAbPresheaf X

/-- The functor `algebraAbPresheaf` preserves fibre products. -/
instance preservesLimitsOfShape_algebraAbPresheaf (X : Scheme.{u}) :
    PreservesLimitsOfShape WalkingCospan (algebraAbPresheaf X) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Under.forget X.sheaf ⋙ ringAbPresheaf X))

/-- The presheaf of abelian groups of a sheaf of algebras is that of its underlying module. -/
def algebraAbPresheafIso (X : Scheme.{u}) :
    algebraAbPresheaf X ≅
      AlgebraSheaf.underlyingModuleFunctor X ⋙ Scheme.Modules.toPresheaf X :=
  Iso.refl _

/-- The presheaf of abelian groups of the underlying module preserves fibre products. -/
instance preservesLimitsOfShape_underlyingModuleFunctor_toPresheaf (X : Scheme.{u}) :
    PreservesLimitsOfShape WalkingCospan
      (AlgebraSheaf.underlyingModuleFunctor X ⋙ Scheme.Modules.toPresheaf X) :=
  preservesLimitsOfShape_of_natIso (algebraAbPresheafIso X)

/-- The underlying module of a fibre product of sheaves of algebras is the fibre product of the
underlying modules. -/
instance preservesLimitsOfShape_underlyingModuleFunctor (X : Scheme.{u}) :
    PreservesLimitsOfShape WalkingCospan (AlgebraSheaf.underlyingModuleFunctor X) :=
  preservesLimitsOfShape_of_reflects_of_preserves _ (Scheme.Modules.toPresheaf X)

/-- The underlying module of a quasi-coherent sheaf of algebras is quasi-coherent. -/
instance isQuasicoherent_underlyingModuleFunctor_obj (X : Scheme.{u})
    (A : AlgebraSheaf X) [A.IsQuasicoherent] :
    ((AlgebraSheaf.underlyingModuleFunctor X).obj A).IsQuasicoherent :=
  ‹_›

/-! ### Fibre products of quasi-coherent modules -/

/-- A fibre product of quasi-coherent modules is quasi-coherent. -/
instance isQuasicoherent_fibreProductModules {X : Scheme.{u}} {M N P : X.Modules}
    (f : M ⟶ P) (g : N ⟶ P) [M.IsQuasicoherent] [N.IsQuasicoherent] [P.IsQuasicoherent] :
    (pullback f g).IsQuasicoherent :=
  have e : kernel (biprod.desc f (-g)) ≅ pullback f g :=
    IsLimit.conePointUniqueUpToIso (kernelIsKernel (biprod.desc f (-g)))
      (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct f g)
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e
    (QcohLimits.isQuasicoherent_kernel (biprod.desc f (-g)))

/-! ### Direct images -/

/-- The underlying module of the direct image of a sheaf of algebras is the direct image of its
underlying module. -/
def underlyingModulePushforwardIso {U X : Scheme.{u}} (j : U ⟶ X) (B : AlgebraSheaf U) :
    AlgebraSheaf.underlyingModule ((algebraPushforward j).obj B) ≅
      (Scheme.Modules.pushforward j).obj (AlgebraSheaf.underlyingModule B) :=
  Iso.refl _

/-- The direct image of a quasi-coherent sheaf of algebras along a quasi-compact open immersion is
quasi-coherent, a case of [Stacks, Tag 01LC] and [EGA, I 9.4.2]. -/
instance isQuasicoherent_algebraPushforward {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] (B : AlgebraSheaf U) [B.IsQuasicoherent] :
    ((algebraPushforward j).obj B).IsQuasicoherent :=
  have : QuasiSeparated j := inferInstance
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (underlyingModulePushforwardIso j B).symm
    (AlgebraicGeometry.pushforward_isQuasicoherent j (AlgebraSheaf.underlyingModule B))

end DCAG.AlgebraicGeometry.AlgebraFibreProduct
