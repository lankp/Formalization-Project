/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/DerivedPushforwardComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism

/-!
# The derived direct image along a closed immersion

## Main definitions

* `DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived`: the functor that an exact functor
  gives on derived categories is isomorphic to the chosen right derived functor.

## Main results

* `DCAG.ClosedImmersion.preservesFiniteLimits_modulePushforward`: the direct image of modules is
  left exact.
* `DCAG.ClosedImmersion.preservesEpimorphisms_modulePushforward`: the direct image of modules along
  a closed embedding preserves epimorphisms.
* `DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward`: the direct image of modules
  along a closed embedding is right exact.
* `DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward_of_isIso_base`: the direct image
  of modules along a morphism that is a homeomorphism is right exact.
* `DCAG.ClosedImmersion.preservesEpimorphisms_modulePushforward_of_isClosedImmersion`: the direct
  image of modules along a closed immersion of schemes preserves epimorphisms.
* `DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward_of_isClosedImmersion`: the direct
  image of modules along a closed immersion of schemes is right exact.
* `DCAG.ClosedImmersion.preservesFiniteColimits_pushforward`: the functor
  `Scheme.Modules.pushforward` of a closed immersion is right exact.
* `DCAG.ClosedImmersion.isRightDerivedFunctor_mapDerivedCategory`: the functor that an exact functor
  gives on derived categories is its right derived functor.
* `DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived_fac_app`: the isomorphism
  `mapDerivedCategoryIsoTotalRightDerived` is compatible with the morphisms from the functor on
  homotopy categories.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open TopCat.Presheaf

namespace DCAG.ClosedImmersion

universe w₁ w₂ v₁ v₂ u₁ u₂ v u

/-! ### Stalks of a pushforward of presheaves -/

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor in
/-- The homomorphism from the stalk of `f_* F` at `f x` to that of `F` at `x` is natural in `F`. -/
theorem stalkPushforward_naturality {C : Type u} [Category.{v} C] [HasColimits C]
    {X Y : TopCat.{v}} (f : X ⟶ Y) {F G : X.Presheaf C} (α : F ⟶ G) (x : X) :
    (stalkFunctor C (f x)).map ((TopCat.Presheaf.pushforward C f).map α) ≫
        G.stalkPushforward C f x =
      F.stalkPushforward C f x ≫ (stalkFunctor C x).map α := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hxU ↦ ?_
  rw [stalkFunctor_map_germ_assoc, stalkPushforward_germ, stalkPushforward_germ_assoc]
  exact (stalkFunctor_map_germ ((Opens.map f).obj U) x hxU α).symm

/-! ### Exactness of pushforward along a closed embedding of ringed spaces -/

/-- The direct image of modules is left exact. -/
@[stacks 08KS "exactness only; full faithfulness and the essential image are not covered"]
instance preservesFiniteLimits_modulePushforward
    {Z X : RingedSpace.{u, u}} (i : Z ⟶ X) :
    PreservesFiniteLimits (modulePushforward i) :=
  have : (modulePushforward i).IsRightAdjoint := modulePushforward_isRightAdjoint i
  inferInstance

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor in
/-- A morphism of presheaves on `Z` that is surjective on the stalk at `z` has a direct image that
is surjective on the stalk at `i z`. -/
private theorem surjective_stalkFunctor_map_pushforward {Z X : TopCat.{u}} (i : Z ⟶ X)
    (hi : Topology.IsInducing i) {F G : TopCat.Presheaf AddCommGrpCat.{u} Z} (f : F ⟶ G) (z : Z)
    (hf : Function.Surjective ((stalkFunctor AddCommGrpCat.{u} z).map f)) :
    Function.Surjective ((stalkFunctor AddCommGrpCat.{u} (i z)).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).map f)) := by
  have hb (P : TopCat.Presheaf AddCommGrpCat.{u} Z) :
      Function.Bijective (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i P z) :=
    have := stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u} hi P z
    ConcreteCategory.bijective_of_isIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i P z)
  have h : Function.Surjective ((stalkFunctor AddCommGrpCat.{u} (i z)).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).map f) ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i G z) := by
    rw [stalkPushforward_naturality i f z]
    exact hf.comp (hb F).2
  intro b
  obtain ⟨a, ha⟩ := h (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i G z b)
  exact ⟨a, (hb G).1 ha⟩

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor in
/-- The direct image of modules along a closed embedding preserves epimorphisms. -/
theorem preservesEpimorphisms_modulePushforward {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)
    (hi : Topology.IsClosedEmbedding i.hom.base) :
    (modulePushforward i).PreservesEpimorphisms where
  preserves {M N} f hf := by
    have hf' : Epi f := hf
    have hsurj : TopCat.Presheaf.IsLocallySurjective
        ((PresheafOfModules.toPresheaf (structureSheafRing Z).obj).map f.val) :=
      DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi f
    rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks] at hsurj
    apply DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective
    rw [show Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier)
        ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).map
          ((modulePushforward i).map f).val) =
        TopCat.Presheaf.IsLocallySurjective
          ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} i.hom.base).map
            ((PresheafOfModules.toPresheaf (structureSheafRing Z).obj).map f.val)) from rfl,
      TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro x
    by_cases hx : x ∈ Set.range (ConcreteCategory.hom i.hom.base)
    · obtain ⟨z, rfl⟩ := hx
      exact surjective_stalkFunctor_map_pushforward i.hom.base hi.isInducing _ z (hsurj z)
    · have hterm := ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange
        i.hom.base N.isSheaf hi x hx
      intro b
      refine ⟨0, ?_⟩
      have h1 : (𝟙 _ : _ ⟶ _) = 0 := hterm.hom_ext _ _
      have h2 := congrArg (fun φ ↦ (ConcreteCategory.hom φ) b) h1
      rw [map_zero]
      simp only [AddCommGrpCat.hom_zero] at h2
      exact h2.symm

/-- The direct image of modules along a closed embedding is right exact. -/
@[stacks 08KS "exactness only; full faithfulness and the essential image are not covered"]
theorem preservesFiniteColimits_modulePushforward {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)
    (hi : Topology.IsClosedEmbedding i.hom.base) :
    PreservesFiniteColimits (modulePushforward i) :=
  have := preservesEpimorphisms_modulePushforward i hi
  have : (modulePushforward i).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The direct image of modules along a morphism that is a homeomorphism is right exact. -/
instance preservesFiniteColimits_modulePushforward_of_isIso_base
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) [hf : IsIso f.hom.base] :
    PreservesFiniteColimits (modulePushforward f) :=
  preservesFiniteColimits_modulePushforward f
    ((TopCat.isIso_iff_isHomeomorph f.hom.base).mp hf).isClosedEmbedding

/-- The direct image of modules along a closed immersion of schemes preserves epimorphisms. -/
instance preservesEpimorphisms_modulePushforward_of_isClosedImmersion
    {Z X : Scheme.{u}} (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] :
    (modulePushforward i.toLRSHom.toShHom).PreservesEpimorphisms :=
  preservesEpimorphisms_modulePushforward _ (isClosedEmbedding_base_toShHom i)

/-- The direct image of modules along a closed immersion of schemes is right exact. -/
instance preservesFiniteColimits_modulePushforward_of_isClosedImmersion
    {Z X : Scheme.{u}} (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] :
    PreservesFiniteColimits (modulePushforward i.toLRSHom.toShHom) :=
  preservesFiniteColimits_modulePushforward _ (isClosedEmbedding_base_toShHom i)

/-- The functor `Scheme.Modules.pushforward` of a closed immersion is right exact. -/
instance preservesFiniteColimits_pushforward {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    PreservesFiniteColimits (Scheme.Modules.pushforward i) :=
  inferInstanceAs (PreservesFiniteColimits
    (RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom))

/-! ### An exact functor is its own total right derived functor -/

section ExactFunctor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The functor that an exact functor gives on derived categories is its right derived functor. -/
instance isRightDerivedFunctor_mapDerivedCategory :
    F.mapDerivedCategory.IsRightDerivedFunctor F.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ F.mapDerivedCategoryFactorsh

/-- An exact functor has a right derived functor. -/
instance hasRightDerivedFunctor_mapHomotopyCategory_comp_Qh :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ)) :=
  Functor.HasRightDerivedFunctor.mk' F.mapDerivedCategory F.mapDerivedCategoryFactorsh.inv

/-- The functor that an exact functor gives on derived categories is isomorphic to the chosen right
derived functor. -/
noncomputable def mapDerivedCategoryIsoTotalRightDerived :
    F.mapDerivedCategory ≅
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ)) :=
  Functor.rightDerivedUnique F.mapDerivedCategory _
    F.mapDerivedCategoryFactorsh.inv
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ))

/-- The isomorphism `mapDerivedCategoryIsoTotalRightDerived` is compatible with the morphisms from
the functor on homotopy categories. -/
@[reassoc]
theorem mapDerivedCategoryIsoTotalRightDerived_fac_app
    (M : HomotopyCategory C₁ (ComplexShape.up ℤ)) :
    F.mapDerivedCategoryFactorsh.inv.app M ≫
        (mapDerivedCategoryIsoTotalRightDerived F).hom.app (DerivedCategory.Qh.obj M) =
      ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ))).app M := by
  simp [mapDerivedCategoryIsoTotalRightDerived]

end ExactFunctor

end DCAG.ClosedImmersion

end
