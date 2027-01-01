/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/HigherDirectImageFiniteLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow
public import Preliminaries.ModulesOnSites.Sheaf.SheafFlatCover
public import Preliminaries.SheavesOfModules.InjectiveTensor
public import Preliminaries.SheavesOfModules.ProjectionFormula.HigherDirectImage
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.FiniteLocallyFree
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite

/-!
# The projection formula for the higher direct images along a finite locally free module

Let `f : X ⟶ Y` be a morphism of schemes, `ℱ` an `𝒪_X`-module and `ℰ` a finite locally free
`𝒪_Y`-module: locally on `Y`, a finite direct sum of copies of `𝒪_Y`. Then

* `R^q f_*(ℱ ⊗_{𝒪_X} f^*ℰ) ≅ (R^q f_*ℱ) ⊗_{𝒪_Y} ℰ` for every `q`, naturally in `ℱ`;
* the same in the bounded below derived category, `D(- ⊗ f^*ℰ) ⋙ Rf_* ≅ Rf_* ⋙ D(- ⊗ ℰ)`.

The proof takes an injective resolution `ℱ → ℐ^•`. Since `f^*ℰ` is finite locally free, `ℐ^• ⊗ f^*ℰ`
is again an injective resolution
(`DCAG.SheafOfModules.OnSpace.injective_tensorSheaf_of_finiteLocallyFree`), so the formula follows
from its case in degree zero, `f_*(𝒢 ⊗ f^*ℰ) ≅ f_*𝒢 ⊗ ℰ`, which is
`DCAG.AffineProjectionFormula.isIso_projectionFormulaMap_of_isFiniteLocallyFree`. The passage to the
derived categories is `DCAG.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso`; it needs
that the two tensor functors are additive and exact.

## Main definitions

* `DCAG.ProjectionFormula.tensorRightOfIsoTensorRight`: tensoring on the right in the tensor-product
  bifunctor of a ringed space is tensoring on the right in the monoidal structure
  `DCAG.SheafOfModules.OnSpace.monoidal`.
* `DCAG.ProjectionFormula.pushforwardTensorRightFiniteLocallyFreeNatIso`: the formula in degree zero
  as a natural isomorphism of functors.
* `DCAG.ProjectionFormula.derivedPushforwardTensorRightFiniteLocallyFreePlusIso`: the formula in
  `D⁺`.
* `DCAG.ProjectionFormula.higherDirectImageTensorRightFiniteLocallyFreeIso`: the formula in each
  degree.

## Implementation notes

A finite locally free module has a left dual `ℰ^∨`
(`DCAG.SheafOfModules.OnSpace.dualSheafExactPairing`). So `- ⊗ ℰ` is a left and a right adjoint,
hence exact.

In positive degree the isomorphism is not compared with a canonical map; in degree zero it is the
canonical map.

## References

* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 01E7](https://stacks.math.columbia.edu/tag/01E7)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf TopCat.Presheaf.IsSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.RingedSpace
open scoped CategoryTheory.Prod

universe u

namespace DCAG.ProjectionFormula

attribute [local instance] HasDerivedCategory.standard

-- As in `ProjectionFormula/HigherDirectImage.lean`: instance search reaches for
-- `HomotopyCategory.Plus.hasPointwiseRightDerivedFunctorAt_of_injective`, which applies at an
-- arbitrary object, before the instance deducing the same conclusion from `EnoughInjectives`.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Tensoring on the right by a finite locally free module is exact -/

section Exact

attribute [local instance] DCAG.SheafOfModules.OnSpace.monoidal

open MonoidalCategory

/-- **The bifunctor spelling of tensoring on the right is the monoidal one.** On objects the two
agree by `rfl`; on morphisms
`DCAG.SheafOfModules.OnSpace.tensorHom_eq` together with
`CategoryTheory.MonoidalCategory.tensorHom_id` rewrites the monoidal whiskering to the same
thing.

The ambient category is that of the modules over `structureSheafRing`, the form of the structure
sheaf of rings that carries the monoidal instance. -/
def tensorRightOfIsoTensorRight (W : AlgebraicGeometry.RingedSpace.{u, u})
    (E : SheafOfModules.{u} (structureSheafRing W)) :
    tensorRightOf (C := SheafOfModules.{u} (structureSheafRing W))
        ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} W.sheaf)))
        E ≅ MonoidalCategory.tensorRight E :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (DCAG.SheafOfModules.OnSpace.tensorHom_eq W g (𝟙 E)).symm.trans
      (tensorHom_id g E))

section RingedSpace

variable (W : AlgebraicGeometry.RingedSpace.{u, u})
  (E : SheafOfModules.{u} (structureSheafRing W))
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

/-- A finite locally free module has a left dual ([Stacks, Tag 0FNV]). -/
private theorem nonempty_exactPairing_dualSheaf :
    Nonempty (ExactPairing E (DCAG.SheafOfModules.OnSpace.dualSheaf W E)) :=
  ⟨DCAG.SheafOfModules.OnSpace.dualSheafExactPairing W E
    (DCAG.SheafOfModules.OnSpace.isLocallyFiniteFreeSummand_of_isFiniteLocallyFree W E)⟩

/-- **Tensoring on the right by a finite locally free module is a left adjoint**, with right adjoint
`- ⊗ ℰ^∨`: a finite locally free module is locally a direct summand of a finite free one, so it has
a left dual. -/
theorem isLeftAdjoint_tensorRight : Functor.IsLeftAdjoint (MonoidalCategory.tensorRight E) := by
  obtain ⟨_⟩ := nonempty_exactPairing_dualSheaf W E
  exact (tensorRightAdjunction E
    (DCAG.SheafOfModules.OnSpace.dualSheaf W E)).isLeftAdjoint

/-- **Tensoring on the left by a finite locally free module is a right adjoint**, with left adjoint
`ℰ^∨ ⊗ -`: this is the left dual, read on the other side. -/
theorem isRightAdjoint_tensorLeft : Functor.IsRightAdjoint (MonoidalCategory.tensorLeft E) := by
  obtain ⟨_⟩ := nonempty_exactPairing_dualSheaf W E
  exact (tensorLeftAdjunction E
    (DCAG.SheafOfModules.OnSpace.dualSheaf W E)).isRightAdjoint

/-- `- ⊗ ℰ` preserves finite colimits, being a left adjoint. -/
theorem preservesFiniteColimits_tensorRight :
    PreservesFiniteColimits (MonoidalCategory.tensorRight E) := by
  have := isLeftAdjoint_tensorRight W E
  infer_instance

/-- `- ⊗ ℰ` preserves zero morphisms, being a left adjoint. -/
theorem preservesZeroMorphisms_tensorRight :
    (MonoidalCategory.tensorRight E).PreservesZeroMorphisms := by
  have := isLeftAdjoint_tensorRight W E
  infer_instance

/-- `- ⊗ ℰ` preserves finite limits: `ℰ ⊗ -` is a right adjoint, and the braiding
`DCAG.SheafOfModules.OnSpace.tensorLeftTensorRightIso` identifies the two. -/
theorem preservesFiniteLimits_tensorRight :
    PreservesFiniteLimits (MonoidalCategory.tensorRight E) := by
  have := isRightAdjoint_tensorLeft W E
  have : PreservesFiniteLimits (MonoidalCategory.tensorLeft E) := inferInstance
  exact preservesFiniteLimits_of_natIso
    (DCAG.SheafOfModules.OnSpace.tensorLeftTensorRightIso W E)

end RingedSpace

section SchemeSpelling

variable (Z : Scheme.{u}) (E : Z.Modules)
  [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

/-- The finite local freeness of `ℰ`, re-spelled at the ringed space `Z.toRingedSpace`. It has to
be a declaration of its own: the hypothesis cannot be re-ascribed inline inside the
`@`-applications below. -/
theorem isFiniteLocallyFree_toRingedSpace :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (E : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) := hE

/-- **Tensoring on the right by a finite locally free module preserves finite limits.** -/
instance preservesFiniteLimits_tensorRight_of_isFiniteLocallyFree :
    PreservesFiniteLimits (tensorRightInvertible Z E) := by
  have h1 : PreservesFiniteLimits (MonoidalCategory.tensorRight
      (C := SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) E) :=
    @preservesFiniteLimits_tensorRight Z.toRingedSpace E (isFiniteLocallyFree_toRingedSpace Z E)
  exact @preservesFiniteLimits_of_natIso _ _ _ _ _ _
    (tensorRightOfIsoTensorRight Z.toRingedSpace E).symm h1

/-- **Tensoring on the right by a finite locally free module preserves finite colimits.** -/
instance preservesFiniteColimits_tensorRight_of_isFiniteLocallyFree :
    PreservesFiniteColimits (tensorRightInvertible Z E) := by
  have h1 : PreservesFiniteColimits (MonoidalCategory.tensorRight
      (C := SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) E) :=
    @preservesFiniteColimits_tensorRight Z.toRingedSpace E (isFiniteLocallyFree_toRingedSpace Z E)
  exact @preservesFiniteColimits_of_natIso _ _ _ _ _ _
    (tensorRightOfIsoTensorRight Z.toRingedSpace E).symm h1

/-- **Tensoring on the right by a finite locally free module is additive**, preserving binary
products and the zero object. -/
instance additive_tensorRight_of_isFiniteLocallyFree : (tensorRightInvertible Z E).Additive := by
  have := preservesFiniteLimits_tensorRight_of_isFiniteLocallyFree Z E
  have : (tensorRightInvertible Z E).PreservesZeroMorphisms := by
    have h0 : (MonoidalCategory.tensorRight
        (C := SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) E).PreservesZeroMorphisms :=
      @preservesZeroMorphisms_tensorRight Z.toRingedSpace E (isFiniteLocallyFree_toRingedSpace Z E)
    exact @Functor.preservesZeroMorphisms_of_iso _ _ _ _ _ _ _ _ h0
      (tensorRightOfIsoTensorRight Z.toRingedSpace E).symm
  exact Functor.additive_of_preserves_binary_products _

/-- **[Stacks, Tag 01E7]**: an injective module tensored on the right by a finite locally free
module is injective. This is
`DCAG.SheafOfModules.OnSpace.injective_tensorSheaf_of_finiteLocallyFree` with the two tensor
factors exchanged along the braiding of the tensor product. -/
theorem injective_tensorRightInvertible_obj_of_isFiniteLocallyFree (I : Z.Modules)
    (hI : Injective I) :
    Injective ((tensorRightInvertible Z E).obj I) := by
  have hI' : Injective (I : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) := hI
  have h : Injective
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).obj (E)).obj (I))) :=
    @DCAG.SheafOfModules.OnSpace.injective_tensorSheaf_of_finiteLocallyFree
      Z.toRingedSpace I E hI' (isFiniteLocallyFree_toRingedSpace Z E)
  exact Injective.of_iso
    (DCAG.SheafOfModules.TensorPresentations.tensorSheafSwap Z.toRingedSpace E I) h

end SchemeSpelling

end Exact

/-! ### The degree-zero formula, as a natural isomorphism -/

section Zero

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
  [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

/-- **[Stacks, Tag 01C6] is stable under inverse image**: the pullback of a finite locally free
module is finite locally free. This is
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme`, made an instance at the
`AlgebraicGeometry.Scheme.Modules.pullback` spelling, which instance search does not reach on its
own. -/
@[ega "0 5.4.5" "special case"]
instance isFiniteLocallyFree_schemeModulesPullback :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback f).obj E) :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme f E hE

/-- **The projection formula for a finite locally free module, in degree zero and naturally in
the module on the source**: `(- ⊗_{𝒪_X} f^*ℰ) ⋙ f_* ≅ f_* ⋙ (- ⊗_{𝒪_Y} ℰ)`. Each component is
invertible by
`DCAG.AffineProjectionFormula.isIso_projectionFormulaMap_of_isFiniteLocallyFree`, whose
hypothesis is the pointwise form of finite local freeness that
`DCAG.Modules.isFiniteLocallyFree_iff_localGenerators` supplies. -/
def pushforwardTensorRightFiniteLocallyFreeNatIso :
    tensorRightInvertible X ((Scheme.Modules.pullback f).obj E) ⋙
        Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward f ⋙ tensorRightInvertible Y E :=
  haveI : ∀ A, IsIso ((pushforwardTensorRightNatTrans f E).app A) := fun A =>
    DCAG.AffineProjectionFormula.isIso_projectionFormulaMap_of_isFiniteLocallyFree f A E
      fun x => (DCAG.Modules.isFiniteLocallyFree_iff_localGenerators E).mpr hE x
  haveI := NatIso.isIso_of_isIso_app (pushforwardTensorRightNatTrans f E)
  (asIso (pushforwardTensorRightNatTrans f E)).symm

/-- **An injective module tensored by `f^*ℰ` is right acyclic for `f_*`**: it is again injective
([Stacks, Tag 01E7]), `f^*ℰ` being finite locally free, and an injective object is right acyclic for
every additive functor ([Stacks, Tag 0157]). -/
theorem rightAcyclic_pushforward_tensorRightFiniteLocallyFree (I : X.Modules)
    (hI : Injective I) :
    (Scheme.Modules.pushforward f).rightAcyclic
      ((tensorRightInvertible X ((Scheme.Modules.pullback f).obj E)).obj I) :=
  have := injective_tensorRightInvertible_obj_of_isFiniteLocallyFree X
    ((Scheme.Modules.pullback f).obj E) I hI
  Functor.rightAcyclic_of_injective (Scheme.Modules.pushforward f) _

end Zero

/-! ### The projection formula in every degree, and in `D⁺` -/

section Higher

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

/-- **The projection formula in `D⁺` for a morphism of schemes**: for `f : X ⟶ Y` and a
**finite locally free** `𝒪_Y`-module `ℰ`,

`D(- ⊗_{𝒪_X} f^*ℰ) ⋙ Rf_* ≅ Rf_* ⋙ D(- ⊗_{𝒪_Y} ℰ)`

as functors `D⁺(𝒪_X) ⥤ D⁺(𝒪_Y)`: the projection formula in the bounded below derived category,
for an arbitrary morphism of schemes, every object of `D⁺(𝒪_X)` and `ℰ` of arbitrary rank.

Tensoring by a finite locally free module is additive and exact, since the module has a left dual,
and carries injectives to injectives (`injective_tensorRightInvertible_obj_of_isFiniteLocallyFree`);
the degree-zero formula `pushforwardTensorRightFiniteLocallyFreeNatIso` is then upgraded to the
derived categories by `DCAG.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso`. -/
def derivedPushforwardTensorRightFiniteLocallyFreePlusIso :
    (tensorRightInvertible X ((Scheme.Modules.pullback f).obj E)).mapDerivedCategoryPlus ⋙
        (Scheme.Modules.pushforward f).rightDerivedFunctorPlus ≅
      (Scheme.Modules.pushforward f).rightDerivedFunctorPlus ⋙
        (tensorRightInvertible Y E).mapDerivedCategoryPlus :=
  DCAG.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso
    (tensorRightInvertible X ((Scheme.Modules.pullback f).obj E))
    (tensorRightInvertible Y E)
    (Scheme.Modules.pushforward f) (Scheme.Modules.pushforward f)
    (pushforwardTensorRightFiniteLocallyFreeNatIso f E)
    (rightAcyclic_pushforward_tensorRightFiniteLocallyFree f E)

/-- **The projection formula for the higher direct images along a finite locally free module, as
a natural isomorphism of functors**: `(- ⊗_{𝒪_X} f^*ℰ) ⋙ R^n f_* ≅ R^n f_* ⋙ (- ⊗_{𝒪_Y} ℰ)`,
for every integer `n`, for an arbitrary morphism of schemes.

Since `R^n f_* = (·[0]) ⋙ Rf_* ⋙ H^n`, this is read off the `D⁺` clause by the two comparisons
an exact functor satisfies on `D⁺`:
`DCAG.DerivedFunctor.exactMapDerivedCategoryPlusSingle` and
`DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso`. -/
@[stacks 01E8 "in each degree, for a morphism of schemes"]
def higherDirectImageTensorRightFiniteLocallyFreeIso (n : ℤ) :
    tensorRightInvertible X ((Scheme.Modules.pullback f).obj E) ⋙
        (Scheme.Modules.pushforward f).rightDerivedPlus n ≅
      (Scheme.Modules.pushforward f).rightDerivedPlus n ⋙ tensorRightInvertible Y E :=
  Functor.isoWhiskerRight
      (DCAG.DerivedFunctor.exactMapDerivedCategoryPlusSingle
        (tensorRightInvertible X ((Scheme.Modules.pullback f).obj E)) 0).symm
      ((Scheme.Modules.pushforward f).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor Y.Modules n) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor X.Modules 0)
      (Functor.isoWhiskerRight (derivedPushforwardTensorRightFiniteLocallyFreePlusIso f E)
        (DerivedCategory.Plus.homologyFunctor Y.Modules n)) ≪≫
    Functor.isoWhiskerLeft
      (DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙
        (Scheme.Modules.pushforward f).rightDerivedFunctorPlus)
      (Functor.isoWhiskerRight
          (DCAG.DerivedFunctor.exactMapDerivedCategoryPlusIso (tensorRightInvertible Y E))
          (DerivedCategory.Plus.homologyFunctor Y.Modules n) ≪≫
        DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso (tensorRightInvertible Y E) n)

end Higher

end DCAG.ProjectionFormula

end
