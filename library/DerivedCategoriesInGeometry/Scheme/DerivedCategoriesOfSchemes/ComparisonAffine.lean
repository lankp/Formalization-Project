/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/ComparisonAffine.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# The comparison functor is an equivalence on every affine scheme

For an affine scheme `X` the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of
[Stacks, Tag 06VT] is an equivalence ([Stacks, Tag 06Z0]), for every choice of the two derived
categories.

An isomorphism of schemes induces exact equivalences of the categories of modules that preserve
quasi-coherence, and with them equivalences of the derived categories compatible with the
comparison functors. This reduces the statement to `Spec R`.

## Main results

* `DCAG.DerivedQCoh.isEquivalence_derivedQuasicoherentComparison_of_schemeIso`: the comparison
  functor of [Stacks, Tag 06VT] is an equivalence for `X` as soon as it is one for a scheme
  isomorphic to `X`, with the two sides read at independently chosen derived categories.
* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_isAffine_atModel`:
  [Stacks, Tag 06Z0]: the comparison functor is an equivalence for every affine scheme, at every
  model of the two derived categories.

## References

* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe w w' v₁ v₂ u₁ u₂ u

namespace DCAG.DerivedQCoh

/-! ### Restricting an equivalence to a pair of full subcategories -/

/-- An equivalence `E : A ≌ B` carrying an object property `P` of `A` into an object property `Q`
of `B` and carrying `Q` back into `P` restricts to an equivalence `P.FullSubcategory ≌
Q.FullSubcategory`.

The two functors are the liftings of `P.ι ⋙ E.functor` and `Q.ι ⋙ E.inverse`, and the unit and
counit are those of `E` read through the fully faithful inclusions of the subcategories. -/
private def liftEquivalence {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (E : A ≌ B) (P : ObjectProperty A) (Q : ObjectProperty B)
    (hF : ∀ M, P M → Q (E.functor.obj M)) (hG : ∀ N, Q N → P (E.inverse.obj N)) :
    P.FullSubcategory ≌ Q.FullSubcategory :=
  CategoryTheory.Equivalence.mk (Q.lift (P.ι ⋙ E.functor) fun M ↦ hF M.obj M.property)
    (P.lift (Q.ι ⋙ E.inverse) fun N ↦ hG N.obj N.property)
    (Functor.fullyFaithfulCancelRight P.ι (Functor.isoWhiskerLeft P.ι E.unitIso))
    (Functor.fullyFaithfulCancelRight Q.ι (Functor.isoWhiskerLeft Q.ι E.counitIso))

/-! ### Restriction of modules along an open immersion, over `SheafOfModules` -/

/-- Restriction of sheaves of modules along an open immersion `f : X ⟶ Y`, as a functor between the
categories `AlgebraicGeometry.SheafOfModules _.ringCatSheaf`. -/
private def restrictSheaves {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    SheafOfModules.{u} Y.ringCatSheaf ⥤ SheafOfModules.{u} X.ringCatSheaf :=
  Scheme.Modules.restrictFunctor f

/-- Restriction of modules along an open immersion is additive, being computed on sections. -/
private instance additive_restrictSheaves {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictSheaves f).Additive :=
  Scheme.Modules.additive_restrictFunctor f

/-- Restriction of modules along an open immersion is left exact. -/
private instance preservesFiniteLimits_restrictSheaves {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesFiniteLimits (restrictSheaves f) :=
  Scheme.Modules.restrictFunctor_preservesFiniteLimits f

/-- Restriction of modules along an open immersion is right exact, being a left adjoint. -/
private instance preservesFiniteColimits_restrictSheaves {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesFiniteColimits (restrictSheaves f) :=
  inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor f))

/-- The restriction of a quasi-coherent module along an open immersion is quasi-coherent: a
presentation of the module pulls back to a presentation of its restriction. -/
private theorem isQuasicoherent_restrictSheaves {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : SheafOfModules.{u} Y.ringCatSheaf)
    (hM : SheafOfModules.isQuasicoherent Y.ringCatSheaf M) :
    SheafOfModules.isQuasicoherent X.ringCatSheaf ((restrictSheaves f).obj M) :=
  have : M.IsQuasicoherent := hM
  Scheme.Modules.isQuasicoherent_restrictFunctor f M

/-- Restriction along the identity of a scheme is the identity functor on its modules. -/
private def restrictSheavesId (X : Scheme.{u}) : restrictSheaves (𝟙 X) ≅ 𝟭 _ :=
  Scheme.Modules.restrictFunctorId

/-- Restriction along a composite of open immersions is the composite of the restrictions, in the
reverse order. -/
private def restrictSheavesComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f]
    [IsOpenImmersion g] : restrictSheaves (f ≫ g) ≅ restrictSheaves g ⋙ restrictSheaves f :=
  Scheme.Modules.restrictFunctorComp f g

/-- Equal open immersions have isomorphic restriction functors. -/
private def restrictSheavesCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} (hf : f = g)
    [IsOpenImmersion f] [IsOpenImmersion g] : restrictSheaves f ≅ restrictSheaves g :=
  Scheme.Modules.restrictFunctorCongr hf

/-- An isomorphism of schemes induces an equivalence of their categories of modules. Restriction
along `e.inv` and restriction along `e.hom` are mutually quasi-inverse, the unit and counit coming
from the compatibility of restriction with composition and with identities applied to
`e.hom ≫ e.inv = 𝟙 X` and `e.inv ≫ e.hom = 𝟙 Y`. -/
private def restrictSheavesEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    SheafOfModules.{u} X.ringCatSheaf ≌ SheafOfModules.{u} Y.ringCatSheaf :=
  CategoryTheory.Equivalence.mk (restrictSheaves e.inv) (restrictSheaves e.hom)
    ((restrictSheavesId X).symm ≪≫ (restrictSheavesCongr e.hom_inv_id).symm ≪≫
      restrictSheavesComp e.hom e.inv)
    ((restrictSheavesComp e.inv e.hom).symm ≪≫ restrictSheavesCongr e.inv_hom_id ≪≫
      restrictSheavesId Y)

/-! ### Transport of the comparison equivalence -/

/-- An exact additive functor between abelian categories carrying `P` into `Q` induces a functor
of derived categories carrying complexes with cohomology in `P` to complexes with cohomology in
`Q`. -/
private theorem derivedCategoryB_mapDerivedCategory {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w} A]
    [HasDerivedCategory.{w'} B] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (P : ObjectProperty A) (Q : ObjectProperty B)
    [Q.IsClosedUnderIsomorphisms] (hF : ∀ M, P M → Q (F.obj M)) (K : DerivedCategory A)
    (hK : DerivedCategoryB.derivedCategoryB P K) :
    DerivedCategoryB.derivedCategoryB Q (F.mapDerivedCategory.obj K) := fun n ↦
  Q.prop_of_iso ((F.mapDerivedCategoryHomologyIso n).app K).symm (hF _ (hK n))

/-- Direct image along an isomorphism of schemes is additive. -/
private instance additive_functor_restrictSheavesEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    (restrictSheavesEquivalence e).functor.Additive :=
  additive_restrictSheaves e.inv

/-- Restriction along an isomorphism of schemes is additive. -/
private instance additive_inverse_restrictSheavesEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    (restrictSheavesEquivalence e).inverse.Additive :=
  additive_restrictSheaves e.hom

/-- Direct image along an isomorphism of schemes is left exact. -/
private instance preservesFiniteLimits_functor_restrictSheavesEquivalence {X Y : Scheme.{u}}
    (e : X ≅ Y) : PreservesFiniteLimits (restrictSheavesEquivalence e).functor :=
  preservesFiniteLimits_restrictSheaves e.inv

/-- Direct image along an isomorphism of schemes is right exact. -/
private instance preservesFiniteColimits_functor_restrictSheavesEquivalence {X Y : Scheme.{u}}
    (e : X ≅ Y) : PreservesFiniteColimits (restrictSheavesEquivalence e).functor :=
  preservesFiniteColimits_restrictSheaves e.inv

/-- Restriction along an isomorphism of schemes is left exact. -/
private instance preservesFiniteLimits_inverse_restrictSheavesEquivalence {X Y : Scheme.{u}}
    (e : X ≅ Y) : PreservesFiniteLimits (restrictSheavesEquivalence e).inverse :=
  preservesFiniteLimits_restrictSheaves e.hom

/-- Restriction along an isomorphism of schemes is right exact. -/
private instance preservesFiniteColimits_inverse_restrictSheavesEquivalence {X Y : Scheme.{u}}
    (e : X ≅ Y) : PreservesFiniteColimits (restrictSheavesEquivalence e).inverse :=
  preservesFiniteColimits_restrictSheaves e.hom

/-- An isomorphism of schemes induces an equivalence of their categories of quasi-coherent
modules. -/
private def quasicoherentEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ≌
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory :=
  liftEquivalence (restrictSheavesEquivalence e) _ _
    (fun M hM ↦ isQuasicoherent_restrictSheaves e.inv M hM)
    (fun N hN ↦ isQuasicoherent_restrictSheaves e.hom N hN)

/-- Direct image of quasi-coherent modules along an isomorphism of schemes is additive. -/
private instance additive_functor_quasicoherentEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    (quasicoherentEquivalence e).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

section

variable {X Y : Scheme.{u}} (e : X ≅ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} Y.ringCatSheaf)]

/-- An isomorphism of schemes induces an equivalence of their derived categories of complexes with
quasi-coherent cohomology. -/
private def derivedQuasicoherentEquivalence :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory ≌
      (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).FullSubcategory :=
  liftEquivalence (CategoryTheory.Equivalence.mapDerivedCategory (restrictSheavesEquivalence e)) _ _
    (derivedCategoryB_mapDerivedCategory (restrictSheavesEquivalence e).functor _ _
      fun M hM ↦ isQuasicoherent_restrictSheaves e.inv M hM)
    (derivedCategoryB_mapDerivedCategory (restrictSheavesEquivalence e).inverse _ _
      fun N hN ↦ isQuasicoherent_restrictSheaves e.hom N hN)

variable [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]
  [HasDerivedCategory.{w'} (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory]

/-- The comparison functors of [Stacks, Tag 06VT] commute with the equivalences induced by an
isomorphism of schemes. -/
private def quasicoherentEquivalenceCompComparisonIso :
    (quasicoherentEquivalence e).functor.mapDerivedCategory ⋙
        derivedQuasicoherentComparison.{w'} Y ≅
      derivedQuasicoherentComparison.{w} X ⋙ (derivedQuasicoherentEquivalence e).functor :=
  Functor.fullyFaithfulCancelRight
    (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).ι
    (Functor.isoWhiskerLeft (quasicoherentEquivalence e).functor.mapDerivedCategory
        (derivedQuasicoherentComparisonCompι.{w'} Y) ≪≫
      DCAG.DerivedFunctor.mapDerivedCategoryCompIso (quasicoherentEquivalence e).functor
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
        (Iso.refl ((quasicoherentEquivalence e).functor ⋙
          (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι)) ≪≫
      (DCAG.DerivedFunctor.mapDerivedCategoryCompIso
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι
          (restrictSheavesEquivalence e).functor).symm ≪≫
      Functor.isoWhiskerRight (derivedQuasicoherentComparisonCompι.{w} X).symm
        (restrictSheavesEquivalence e).functor.mapDerivedCategory)

end

/-- The comparison functor of [Stacks, Tag 06VT] is an equivalence for `X` if it is one for a scheme
`Y` isomorphic to `X`, for independent choices of the derived categories on both sides. -/
theorem isEquivalence_derivedQuasicoherentComparison_of_schemeIso {X Y : Scheme.{u}} (e : X ≅ Y)
    [hX : HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    [hXq : HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]
    [hY : HasDerivedCategory.{w'} (SheafOfModules.{u} Y.ringCatSheaf)]
    [hYq : HasDerivedCategory.{w'} (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory]
    (h : (derivedQuasicoherentComparison.{w'} Y).IsEquivalence) :
    (derivedQuasicoherentComparison.{w} X).IsEquivalence := by
  have : (quasicoherentEquivalence e).functor.mapDerivedCategory.IsEquivalence :=
    (CategoryTheory.Equivalence.mapDerivedCategory
      (quasicoherentEquivalence e)).isEquivalence_functor
  have : (derivedQuasicoherentComparison.{w} X ⋙
      (derivedQuasicoherentEquivalence.{w, w'} e).functor).IsEquivalence :=
    Functor.isEquivalence_of_iso (quasicoherentEquivalenceCompComparisonIso.{w, w'} e)
  exact Functor.isEquivalence_of_comp_right (derivedQuasicoherentComparison.{w} X)
    (derivedQuasicoherentEquivalence.{w, w'} e).functor

/-- For every affine scheme `X` the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of
[Stacks, Tag 06VT] is an equivalence, for every choice of the two derived categories. -/
@[stacks 06Z0 "comparison equivalence, any affine scheme at any model"]
theorem derivedQuasicoherentComparison_isEquivalence_of_isAffine_atModel (X : Scheme.{u})
    [IsAffine X]
    [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory] :
    (derivedQuasicoherentComparison.{w} X).IsEquivalence :=
  isEquivalence_derivedQuasicoherentComparison_of_schemeIso X.isoSpec
    (derivedQuasicoherentComparison_isEquivalence Γ(X, ⊤))

end DCAG.DerivedQCoh
