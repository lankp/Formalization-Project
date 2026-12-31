/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# Cohomology of a sheaf of modules and of its abelian sheaf

Let `F : B ⥤ A` be an exact functor of abelian categories, and let `G : A ⥤ Ab` be left exact and
corepresented by `X`, with `F ⋙ G` corepresented by `Y`. If `Ext X (F.obj I) (n + 1) = 0` for
every injective `I` and all `n`, then `(F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n` for all `n`,
as an isomorphism of `δ`-functors. For the forgetful functor from sheaves of modules to abelian
sheaves and the sections over an object this is Stacks 03FD.

## Main definitions

* `ModuleSheafCohomology.extFunctorObjIsoRightDerived`: the isomorphism of `Ext` out of `X` with
  the right derived functors of `G`.
* `ModuleSheafCohomology.comparisonDeltaIso`: the isomorphism of `δ`-functors.
* `ModuleSheafCohomology.comparisonIso`: its component in degree `n`.
* `ModuleSheafCohomology.sectionsComparisonIso`: the case of the sections over an object of a site.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 010U](https://stacks.math.columbia.edu/tag/010U)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits CategoryTheory.Abelian

namespace ModuleSheafCohomology

section Corepresented

universe v u u'

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A] [HasInjectiveResolutions A]

/-- For an additive left exact functor `G : A ⥤ Ab` corepresented by `X`, the functors `Ext X - n`
are the right derived functors of `G`. -/
def extFunctorObjIsoRightDerived (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G]
    (X : A) (α : G ≅ preadditiveCoyoneda.obj (op X)) :
    ∀ n : ℕ, extFunctorObj X n ≅ G.rightDerived n
  | 0 => extZeroIsoCoyoneda X ≪≫ α.symm ≪≫ G.rightDerivedZeroIsoSelf.symm
  | n + 1 => (rightDerivedCoyonedaSuccIso X n).symm ≪≫ rightDerivedIso α.symm (n + 1)

end Corepresented

section Comparison

universe v u u'

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A] [HasInjectiveResolutions A]
  {B : Type u'} [Category.{v} B] [Abelian B] [HasExt.{v} B] [HasInjectiveResolutions B]
  [EnoughInjectives B]

/-- The right derived functors of a left exact functor `H` corepresented by `Y`, as a `δ`-functor.
-/
@[ega "0 12.1.1" "more general"]
def selfDerivedDeltaFunctor (H : B ⥤ Ab.{v}) [H.Additive] [PreservesFiniteLimits H] (Y : B)
    (γ : H ≅ preadditiveCoyoneda.obj (op Y)) : DeltaFunctor B Ab.{v} :=
  (extDeltaFunctor (𝟭 B) Y).ofIso (fun n ↦ H.rightDerived n)
    (fun n ↦ extFunctorObjIsoRightDerived H Y γ n)

/-- The `δ`-functor of the right derived functors of `H` is universal. -/
lemma selfDerivedDeltaFunctor_isUniversal (H : B ⥤ Ab.{v}) [H.Additive]
    [PreservesFiniteLimits H] (Y : B) (γ : H ≅ preadditiveCoyoneda.obj (op Y)) :
    (selfDerivedDeltaFunctor H Y γ).IsUniversal :=
  have : (extDeltaFunctor (𝟭 B) Y).IsUniversal :=
    extDeltaFunctor_isUniversal (𝟭 B) Y (by
      intro I _ n e
      change Ext.{v} Y I (n + 1) at e
      exact Ext.eq_zero_of_injective e)
  DeltaFunctor.ofIso_isUniversal _ _ _

/-- The functors `F ⋙ G.rightDerived n`, for `F` exact and `G` left exact and corepresented by `X`,
as a `δ`-functor. -/
@[sga "4 V 2.1.1" "more general"]
def derivedDeltaFunctor (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G] (X : A)
    (α : G ≅ preadditiveCoyoneda.obj (op X)) : DeltaFunctor B Ab.{v} :=
  (extDeltaFunctor F X).ofIso (fun n ↦ F ⋙ G.rightDerived n)
    (fun n ↦ Functor.isoWhiskerLeft F (extFunctorObjIsoRightDerived G X α n))

omit [HasExt.{v} B] [HasInjectiveResolutions B] in
/-- The `δ`-functor of the functors `F ⋙ G.rightDerived n` is universal if `Ext X (F.obj I) (n + 1)
= 0` for every injective `I` and all `n`. -/
lemma derivedDeltaFunctor_isUniversal (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G] (X : A)
    (α : G ≅ preadditiveCoyoneda.obj (op X))
    (h : ∀ (I : B) [Injective I] (n : ℕ) (e : Ext.{v} X (F.obj I) (n + 1)), e = 0) :
    (derivedDeltaFunctor F G X α).IsUniversal :=
  have : (extDeltaFunctor F X).IsUniversal := extDeltaFunctor_isUniversal F X h
  DeltaFunctor.ofIso_isUniversal _ _ _

variable (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G]

/-- The isomorphism `(F ⋙ G).rightDerived 0 ≅ F ⋙ G.rightDerived 0`, where both sides are `F ⋙ G`.
-/
def degreeZeroIso : (F ⋙ G).rightDerived 0 ≅ F ⋙ G.rightDerived 0 :=
  (F ⋙ G).rightDerivedZeroIsoSelf ≪≫ Functor.isoWhiskerLeft F G.rightDerivedZeroIsoSelf.symm

variable (X : A) (α : G ≅ preadditiveCoyoneda.obj (op X)) (Y : B)
  (β : preadditiveCoyoneda.obj (op Y) ≅ F ⋙ preadditiveCoyoneda.obj (op X))
  (h : ∀ (I : B) [Injective I] (n : ℕ) (e : Ext.{v} X (F.obj I) (n + 1)), e = 0)

/-- The object `Y` corepresents `F ⋙ G` if `X` corepresents `G` and the morphisms out of `Y` are
those from `X` to the image under `F`. -/
def compCorepresentation : F ⋙ G ≅ preadditiveCoyoneda.obj (op Y) :=
  Functor.isoWhiskerLeft F α ≪≫ β.symm

/-- The isomorphism between the `δ`-functors of the right derived functors of `F ⋙ G` and of the
functors `F ⋙ G.rightDerived n` that is `degreeZeroIso` in degree `0`. -/
def comparisonDeltaIso :
    selfDerivedDeltaFunctor (F ⋙ G) Y (compCorepresentation F G X α Y β) ≅
      derivedDeltaFunctor F G X α :=
  haveI := selfDerivedDeltaFunctor_isUniversal (F ⋙ G) Y (compCorepresentation F G X α Y β)
  haveI := derivedDeltaFunctor_isUniversal F G X α h
  DeltaFunctor.IsUniversal.isoOfIso (degreeZeroIso F G)

/-- Let `F` be exact and let `G` be left exact and corepresented by `X`, with `Ext X (F.obj I) (n +
1) = 0` for every injective `I` and all `n`. Then `(F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n`.
-/
def comparisonIso (n : ℕ) : (F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n where
  hom := (comparisonDeltaIso F G X α Y β h).hom.app n
  inv := (comparisonDeltaIso F G X α Y β h).inv.app n
  hom_inv_id := congrArg (fun η ↦ η.app n) (comparisonDeltaIso F G X α Y β h).hom_inv_id
  inv_hom_id := congrArg (fun η ↦ η.app n) (comparisonDeltaIso F G X α Y β h).inv_hom_id

end Comparison

section Site

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})

/-- Taking sections over `U` is an additive functor on abelian sheaves. -/
local instance (U : C) : ((sheafSections J Ab.{u}).obj (op U)).Additive where
  map_add := by intros; rfl

/-- Taking sections over `U` preserves finite limits of abelian sheaves. -/
local instance (U : C) :
    PreservesFiniteLimits ((sheafSections J Ab.{u}).obj (op U)) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J Ab.{u}).symm

attribute [local instance] toSheaf_preservesFiniteColimits

/-- The cohomology over an object `U` of a sheaf of modules is that of its abelian sheaf, in every
degree. -/
def sectionsComparisonIso (U : C) (n : ℕ) :
    (SheafOfModules.toSheaf.{u} R ⋙ (sheafSections J Ab.{u}).obj (op U)).rightDerived n ≅
      SheafOfModules.toSheaf.{u} R ⋙ ((sheafSections J Ab.{u}).obj (op U)).rightDerived n :=
  comparisonIso (SheafOfModules.toSheaf.{u} R) ((sheafSections J Ab.{u}).obj (op U)) _
    (evaluationRepresentation J U)
    ((PresheafOfModules.sheafification (𝟙 R.obj)).obj
      (PresheafOfModules.tensorPresheaf.{u} R.obj (yoneda.obj U ⋙ AddCommGrpCat.free)))
    (tensorSheafHomIso.{u} J R (yoneda.obj U ⋙ AddCommGrpCat.free))
    (fun I _ index extension ↦ ext_eq_zero_of_injective_toSheaf J R I U index extension) n

end Site

end ModuleSheafCohomology
