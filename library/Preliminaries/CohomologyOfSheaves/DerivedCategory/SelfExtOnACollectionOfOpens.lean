/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/SelfExtOnACollectionOfOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion

/-!
# Exact functors with an exact retraction on derived categories

An exact functor `F` with an exact functor `G` such that `F ⋙ G` is isomorphic to the identity
induces a faithful functor on unbounded derived categories.  A faithful functor that commutes with
the shift reflects the vanishing of the groups `Hom(K, L[i])`.

For a sheaf of rings `𝒪` on a space, extension by zero from the open subset `⊤`, followed by the
restriction to an open subset, is exact.

## Main definitions

* `DCAG.DerivedGlueing.mapDerivedCategoryCompIso`: the functor on derived categories induced by a
  composite of exact functors is the composite of the induced functors.

## Main results

* `DCAG.DerivedGlueing.faithful_mapDerivedCategory_of_comp`: the functor induced by `F` is faithful.
* `DCAG.DerivedGlueing.subsingleton_shiftedHom_of_faithful`: a faithful functor reflects the
  vanishing of `Hom(K, L[i])`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ExtensionByZeroModules RingedSpaceModuleAdjunction
open DCAG.Cohomology.UnboundedHigherDirectImage (preimageRestrict
  subsingleton_shiftedHom_preimageRestrict_of_isBasis)

namespace DCAG.DerivedGlueing

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

section Generic

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The functor induced on unbounded derived categories by a composite of exact functors is the
composite of the induced functors. -/
def mapDerivedCategoryCompIso (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : C₂ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [(F ⋙ G).Additive] [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ (F ⋙ G).mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙ G.mapDerivedCategory)
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F.mapDerivedCategory ⋙ G.mapDerivedCategory) (F ⋙ G).mapDerivedCategory
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))
        DerivedCategory.Q)

/-- An exact functor with an exact retraction induces a faithful functor on unbounded derived
categories. -/
theorem faithful_mapDerivedCategory_of_comp (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : C₂ ⥤ C₁) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ⋙ G ≅ 𝟭 C₁) :
    F.mapDerivedCategory.Faithful := by
  have := comp_preservesFiniteLimits F G
  have := comp_preservesFiniteColimits F G
  have h : F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ 𝟭 (DerivedCategory C₁) :=
    mapDerivedCategoryCompIso F G ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ e ≪≫
      DCAG.Homology.mapDerivedCategoryIdIso
  have : (F.mapDerivedCategory ⋙ G.mapDerivedCategory).Faithful :=
    Functor.Faithful.of_iso (F := 𝟭 (DerivedCategory C₁)) h.symm
  exact Functor.Faithful.of_comp F.mapDerivedCategory G.mapDerivedCategory

/-- A faithful functor commuting with the shift reflects the vanishing of a shifted Hom
group. -/
theorem subsingleton_shiftedHom_of_faithful (F : DerivedCategory C₁ ⥤ DerivedCategory C₂)
    [F.Faithful] [F.CommShift ℤ] (K L : DerivedCategory C₁) (i : ℤ)
    (h : Subsingleton (ShiftedHom (F.obj K) (F.obj L) i)) :
    Subsingleton (ShiftedHom K L i) := by
  refine ⟨fun a b => F.map_injective (?_ : F.map a = F.map b)⟩
  exact (cancel_mono ((F.commShiftIso i).hom.app L)).mp (h.elim _ _)

/-- The vanishing of a shifted Hom group only depends on the isomorphism classes of its two
arguments. -/
theorem subsingleton_shiftedHom_of_iso {K L K' L' : DerivedCategory C₁} (eK : K ≅ K')
    (eL : L ≅ L') (i : ℤ) (h : Subsingleton (ShiftedHom K' L' i)) :
    Subsingleton (ShiftedHom K L i) :=
  Equiv.subsingleton (eK.homCongr ((shiftFunctor (DerivedCategory C₁) i).mapIso eL))

end Generic

section Top

attribute [local instance] HasDerivedCategory.standard

variable {T : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology T) RingCat.{u})

/-- Passing from the slice-site model of modules on an open to the open-subspace model, with
the target named in the open-subspace model. -/
abbrev sliceToSubspace (U : Opens T) :
    SheafOfModules.{u} (O.over U) ⥤ SheafOfModules.{u} (resRing U O) :=
  (U.sheafOfModulesEquivOver O).functor

/-- Passing between the two models of modules on an open is additive: it is the identity on the
underlying maps of sheaves. -/
instance sliceToSubspace_additive (U : Opens T) : (sliceToSubspace O U).Additive :=
  ⟨fun {_ _} _ _ => rfl⟩

/-- Passing from the open-subspace model of modules on an open back to the slice-site model,
with the source named in the open-subspace model. -/
abbrev subspaceToSlice (U : Opens T) :
    SheafOfModules.{u} (resRing U O) ⥤ SheafOfModules.{u} (O.over U) :=
  (U.sheafOfModulesEquivOver O).inverse

/-- Passing back between the two models of modules on an open is additive: it is the identity
on the underlying maps of sheaves. -/
instance subspaceToSlice_additive (U : Opens T) : (subspaceToSlice O U).Additive :=
  ⟨fun {_ _} _ _ => rfl⟩

/-- Passing back between the two models of modules on an open preserves finite limits, being
one half of an equivalence. -/
instance subspaceToSlice_preservesFiniteLimits (U : Opens T) :
    PreservesFiniteLimits (subspaceToSlice O U) :=
  inferInstanceAs (PreservesFiniteLimits (U.sheafOfModulesEquivOver O).inverse)

/-- Passing back between the two models of modules on an open preserves finite colimits, being
one half of an equivalence. -/
instance subspaceToSlice_preservesFiniteColimits (U : Opens T) :
    PreservesFiniteColimits (subspaceToSlice O U) :=
  inferInstanceAs (PreservesFiniteColimits (U.sheafOfModulesEquivOver O).inverse)

/-- Passing between the two models of modules on an open preserves finite limits, being one
half of an equivalence. -/
instance sliceToSubspace_preservesFiniteLimits (U : Opens T) :
    PreservesFiniteLimits (sliceToSubspace O U) :=
  inferInstanceAs (PreservesFiniteLimits (U.sheafOfModulesEquivOver O).functor)

/-- Passing between the two models of modules on an open preserves finite colimits, being one
half of an equivalence. -/
instance sliceToSubspace_preservesFiniteColimits (U : Opens T) :
    PreservesFiniteColimits (sliceToSubspace O U) :=
  inferInstanceAs (PreservesFiniteColimits (U.sheafOfModulesEquivOver O).functor)

/-- Restriction of modules to the opens contained in an open is additive. -/
instance overFunctor_additive (U : Opens T) :
    (SheafOfModules.overFunctor.{u} O U).Additive :=
  ⟨fun {_ _} _ _ => rfl⟩

/-- Restriction of modules to an open subspace preserves finite limits, being a right
adjoint. -/
instance jStar_preservesFiniteLimits (U : Opens T) : PreservesFiniteLimits (jStar U O) :=
  letI : PreservesLimitsOfSize.{0, 0} (jStar U O) :=
    (jShriekAdjunction U O).rightAdjoint_preservesLimits
  inferInstance

/-- Restriction of modules to an open subspace preserves finite colimits, being a left
adjoint. -/
instance jStar_preservesFiniteColimits (U : Opens T) : PreservesFiniteColimits (jStar U O) :=
  letI : PreservesColimitsOfSize.{0, 0} (jStar U O) :=
    (jStarAdjunction U O).leftAdjoint_preservesColimits
  inferInstance

/-- Restriction of modules to the opens contained in an open, followed by the passage to the
open-subspace model, is restriction to the open subspace; so it is additive. -/
instance overFunctorCompSliceToSubspace_additive (U : Opens T) :
    (SheafOfModules.overFunctor.{u} O U ⋙ sliceToSubspace O U).Additive :=
  inferInstanceAs ((jStar U O).Additive)

/-- Restriction of modules to the opens contained in an open, followed by the passage to the
open-subspace model, preserves finite limits. -/
instance overFunctorCompSliceToSubspace_preservesFiniteLimits (U : Opens T) :
    PreservesFiniteLimits (SheafOfModules.overFunctor.{u} O U ⋙ sliceToSubspace O U) :=
  inferInstanceAs (PreservesFiniteLimits (jStar U O))

/-- Restriction of modules to the opens contained in an open, followed by the passage to the
open-subspace model, preserves finite colimits. -/
instance overFunctorCompSliceToSubspace_preservesFiniteColimits (U : Opens T) :
    PreservesFiniteColimits (SheafOfModules.overFunctor.{u} O U ⋙ sliceToSubspace O U) :=
  inferInstanceAs (PreservesFiniteColimits (jStar U O))

/-- Extension by zero along `⊤` followed by restriction to the opens contained in an open, read
in the open-subspace model, is additive. -/
instance jShriekTopCompRestriction_additive (U : Opens T) :
    (jShriek (⊤ : Opens T) O ⋙
      (SheafOfModules.overFunctor.{u} O U ⋙ sliceToSubspace O U)).Additive :=
  inferInstance

/-- Extension by zero along `⊤` followed by restriction to the opens contained in an open, read
in the open-subspace model, preserves finite limits. -/
instance jShriekTopCompRestriction_preservesFiniteLimits (U : Opens T) :
    PreservesFiniteLimits (jShriek (⊤ : Opens T) O ⋙
      (SheafOfModules.overFunctor.{u} O U ⋙ sliceToSubspace O U)) :=
  comp_preservesFiniteLimits _ _

/-- Extension by zero along `⊤` followed by restriction to the opens contained in an open, read
in the open-subspace model, preserves finite colimits. -/
instance jShriekTopCompRestriction_preservesFiniteColimits (U : Opens T) :
    PreservesFiniteColimits (jShriek (⊤ : Opens T) O ⋙
      (SheafOfModules.overFunctor.{u} O U ⋙ sliceToSubspace O U)) :=
  comp_preservesFiniteColimits _ _

end Top

end DCAG.DerivedGlueing

end
