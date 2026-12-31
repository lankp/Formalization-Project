/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineComparisonTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EssentialImage
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceModulesAbelian
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Dévissage of `D_QCoh(𝒪_Y)` on an affine scheme

Let `Y` be an affine scheme.  A property of objects of `D(𝒪_Y)` that is invariant under isomorphism,
passes to direct sums of families in `D_QCoh(𝒪_Y)`, satisfies two out of three on distinguished
triangles and holds at every shift of `𝒪_Y` holds at every object of `D_QCoh(𝒪_Y)`.  This is the
affine case in the proof of the projection formula ([Stacks, Tag 08EU]).  The statement for the
derived category of a ring is [Stacks, Tag 09PB]; every object of `D_QCoh(𝒪_Y)` comes from one of
`D(Γ(Y, 𝒪_Y))` by [Stacks, Tag 06Z0].

## Main results

* `DCAG.DerivedQCoh.property_of_isDQCoh_of_isAffine`: the dévissage.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 09PB](https://stacks.math.columbia.edu/tag/09PB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open TopologicalSpace
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u w

namespace DCAG.DerivedQCoh

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens
attribute [local instance] DCAG.AssociatedSheaf.abelianModulesRingSheaf

-- `SheafOfModules (structureSheafRing Y.toRingedSpace)` and `Y.Modules` are one category under two
-- names, which rewriting identifies only through these definitions.
attribute [local implicit_reducible] structureSheafRing CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf TopCat.Sheaf

attribute [local instance] Scheme.Modules.restrictFunctor_preservesFiniteLimits

/-! ### Dévissage along a triangulated functor out of `D(R)` -/

/-- Let `Φ : D(R) ⥤ D(A)` be a triangulated functor and `T` a property of objects of `D(A)` that
satisfies two out of three on distinguished triangles, holds at `Φ` of every shift of the regular
module, and passes to `Φ` of a direct sum if it holds at each summand.  Then `T` holds at `Φ(M)` for
every `M` in `D(R)`; see [Stacks, Tag 09PB]. -/
private theorem property_of_devissage {R : Type u} [Ring R] [Small.{u} R]
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
    (Φ : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory A)
    [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (T : DerivedCategory A → Prop)
    (hsum : ∀ {I : Type u} (Z : I → DerivedCategory (ModuleCat.{u} R)) [HasCoproduct Z],
      (∀ i, T (Φ.obj (Z i))) → T (Φ.obj (∐ Z)))
    (htri : ∀ Δ : Pretriangulated.Triangle (DerivedCategory A),
      Δ ∈ Pretriangulated.distinguishedTriangles →
        (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧ (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂) ∧
        (T Δ.obj₂ → T Δ.obj₃ → T Δ.obj₁))
    (hunit : ∀ k : ℤ, T (Φ.obj (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R (Shrink.{u} R)))⟦k⟧)))
    (M : DerivedCategory (ModuleCat.{u} R)) : T (Φ.obj M) :=
  CochainComplex.KFlat.property_of_coproducts_of_two_out_of_three_of_shifts.2
    (fun N ↦ T (Φ.obj N)) (fun Z _ ↦ hsum Z)
    (fun Δ hΔ ↦ htri (Φ.mapTriangle.obj Δ) (Φ.map_distinguished Δ hΔ)) hunit M

/-! ### Restriction of modules along a morphism of schemes and `D_QCoh` -/

/-- `D_QCoh` is stable under restriction along an open immersion. -/
private theorem isDQCoh_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (K : DerivedCategory Y.Modules) (hK : IsDQCoh (R := Y.ringCatSheaf) K) :
    IsDQCoh (R := X.ringCatSheaf)
      ((Scheme.Modules.restrictFunctor f).mapDerivedCategory.obj K) := by
  intro n
  have h1 : ((DerivedCategory.homologyFunctor Y.Modules n).obj K).IsQuasicoherent := hK n
  have h2 : SheafOfModules.isQuasicoherent X.ringCatSheaf
      ((Scheme.Modules.restrictFunctor f).obj
        ((DerivedCategory.homologyFunctor Y.Modules n).obj K)) :=
    Scheme.Modules.isQuasicoherent_restrictFunctor f _
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (Scheme.Modules.restrictFunctor f) n).app K).symm h2

/-! ### The functor `D(Γ(Y, ⊤)) ⥤ D(𝒪_Y)` on an affine scheme -/

/-- The functor of `modulesRestrictionEquivalence` is additive. -/
private instance additive_modulesRestrictionEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    (modulesRestrictionEquivalence e).functor.Additive :=
  inferInstanceAs ((Scheme.Modules.restrictFunctor e.inv).Additive)

/-- Derived sheafification followed by restriction along `Y ≅ Spec Γ(Y, ⊤)`. -/
private abbrev affineTilde (Y : Scheme.{u}) [IsAffine Y] :
    DerivedCategory (ModuleCat.{u} Γ(Y, ⊤)) ⥤ DerivedCategory Y.Modules :=
  (tilde.functor Γ(Y, ⊤)).mapDerivedCategory ⋙
    (Scheme.Modules.restrictFunctor Y.isoSpec.hom).mapDerivedCategory

/-- `affineTilde Y` commutes with the shifts. -/
private instance commShift_affineTilde (Y : Scheme.{u}) [IsAffine Y] :
    (affineTilde Y).CommShift ℤ :=
  inferInstanceAs (((tilde.functor Γ(Y, ⊤)).mapDerivedCategory ⋙
    (Scheme.Modules.restrictFunctor Y.isoSpec.hom).mapDerivedCategory).CommShift ℤ)

/-- `affineTilde Y` is a triangulated functor. -/
private instance isTriangulated_affineTilde (Y : Scheme.{u}) [IsAffine Y] :
    (affineTilde Y).IsTriangulated :=
  inferInstanceAs (((tilde.functor Γ(Y, ⊤)).mapDerivedCategory ⋙
    (Scheme.Modules.restrictFunctor Y.isoSpec.hom).mapDerivedCategory).IsTriangulated)

/-- Derived sheafification is a left adjoint. -/
private instance isLeftAdjoint_tildeMapDerivedCategory (R : CommRingCat.{u}) :
    ((tilde.functor R).mapDerivedCategory).IsLeftAdjoint :=
  (Adjunction.ofNatIsoLeft (derivedTildeGlobalSectionsAdjunction R).val
    (derivedTildeCompι R)).isLeftAdjoint

/-- Restriction along `Y ≅ Spec Γ(Y, ⊤)` induces an equivalence of derived categories. -/
private instance isEquivalence_restrictIsoSpec (Y : Scheme.{u}) [IsAffine Y] :
    ((Scheme.Modules.restrictFunctor Y.isoSpec.hom).mapDerivedCategory).IsEquivalence :=
  (CategoryTheory.Equivalence.mapDerivedCategory
    (modulesRestrictionEquivalence Y.isoSpec)).isEquivalence_inverse

/-- `affineTilde Y` preserves direct sums. -/
private instance preservesColimitsOfShape_affineTilde (Y : Scheme.{u}) [IsAffine Y]
    (I : Type u) : PreservesColimitsOfShape (Discrete I) (affineTilde Y) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete I)
    ((tilde.functor Γ(Y, ⊤)).mapDerivedCategory ⋙
      (Scheme.Modules.restrictFunctor Y.isoSpec.hom).mapDerivedCategory))

/-- The image of `affineTilde Y` has quasi-coherent cohomology sheaves. -/
private theorem isDQCoh_affineTilde_obj (Y : Scheme.{u}) [IsAffine Y]
    (X : DerivedCategory (ModuleCat.{u} Γ(Y, ⊤))) :
    IsDQCoh (R := Y.ringCatSheaf) ((affineTilde Y).obj X) :=
  isDQCoh_restrict Y.isoSpec.hom _
    (fun n ↦ isQuasicoherent_homology_mapDerivedCategory_obj Γ(Y, ⊤) X n)

/-- `affineTilde Y` of the regular module in degree zero is `𝒪_Y` in degree zero. -/
private def affineTildeUnitIso (Y : Scheme.{u}) [IsAffine Y] :
    (affineTilde Y).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(Y, ⊤)) 0).obj
        (ModuleCat.of ↥Γ(Y, ⊤) (Shrink.{u} ↥Γ(Y, ⊤)))) ≅
      DCAG.Cohomology.DerivedProjectionFormula.singleUnit Y.toRingedSpace :=
  (Scheme.Modules.restrictFunctor Y.isoSpec.hom).mapDerivedCategory.mapIso
      ((Functor.mapDerivedCategorySingleFunctor (tilde.functor Γ(Y, ⊤)) 0).app
        (ModuleCat.of ↥Γ(Y, ⊤) (Shrink.{u} ↥Γ(Y, ⊤)))) ≪≫
    (Functor.mapDerivedCategorySingleFunctor
        (Scheme.Modules.restrictFunctor Y.isoSpec.hom) 0).app _ ≪≫
    (DerivedCategory.singleFunctor Y.Modules 0).mapIso
      ((Scheme.Modules.restrictFunctor Y.isoSpec.hom).mapIso
          ((tilde.functor Γ(Y, ⊤)).mapIso
            (Shrink.linearEquiv ↥Γ(Y, ⊤) ↥Γ(Y, ⊤)).toModuleIso ≪≫ tildeSelf) ≪≫
        Scheme.Modules.restrictUnitIso Y.isoSpec.hom)

/-- **Dévissage of `D_QCoh(𝒪_Y)` on an affine scheme `Y`**, the affine case in the proof of the
projection formula ([Stacks, Tag 08EU]).  Let `T` be a property of objects of `D(𝒪_Y)` that is
invariant under isomorphism, passes to a direct sum of a family of objects with quasi-coherent
cohomology, satisfies two out of three on distinguished triangles, and holds at every shift of
`𝒪_Y`.  Then `T` holds at every object with quasi-coherent cohomology. -/
theorem property_of_isDQCoh_of_isAffine {Y : Scheme.{u}} [IsAffine Y]
    (T : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) → Prop)
    (hiso : ∀ {A B : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))},
      (A ≅ B) → T A → T B)
    (hsum : ∀ {I : Type u}
      (Z : I → DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
      [HasCoproduct Z],
      (∀ i, DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) (Z i)) →
      (∀ i, T (Z i)) → T (∐ Z))
    (htri : ∀ Δ : CategoryTheory.Pretriangulated.Triangle
        (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))),
      Δ ∈ CategoryTheory.Pretriangulated.distinguishedTriangles →
        (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧ (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂) ∧
        (T Δ.obj₂ → T Δ.obj₃ → T Δ.obj₁))
    (hunit : ∀ m : ℤ,
      T ((DCAG.Cohomology.DerivedProjectionFormula.singleUnit Y.toRingedSpace)⟦m⟧))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hK : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) K) :
    T K := by
  -- the restriction equivalence `D(𝒪_Y) ≌ D(𝒪_{Spec Γ(Y, ⊤)})`
  let ED := CategoryTheory.Equivalence.mapDerivedCategory (modulesRestrictionEquivalence Y.isoSpec)
  have hisoY : ∀ {A B : DerivedCategory Y.Modules}, (A ≅ B) → T A → T B := hiso
  -- the hypotheses of the dévissage, transported along `affineTilde Y`
  have hΦsum : ∀ {I : Type u} (Z : I → DerivedCategory (ModuleCat.{u} Γ(Y, ⊤)))
      [HasCoproduct Z], (∀ i, T ((affineTilde Y).obj (Z i))) →
      T ((affineTilde Y).obj (∐ Z)) := by
    intro I Z _ hZ
    exact hisoY (Limits.PreservesCoproduct.iso (affineTilde Y) Z).symm
      (hsum (fun i ↦ (affineTilde Y).obj (Z i))
        (fun i ↦ isDQCoh_affineTilde_obj Y (Z i)) hZ)
  have hΦunit : ∀ k : ℤ, T ((affineTilde Y).obj (((DerivedCategory.singleFunctor
      (ModuleCat.{u} Γ(Y, ⊤)) 0).obj
      (ModuleCat.of ↥Γ(Y, ⊤) (Shrink.{u} ↥Γ(Y, ⊤))))⟦k⟧)) := fun k ↦
    hisoY ((shiftFunctor (DerivedCategory Y.Modules) k).mapIso
      (affineTildeUnitIso Y).symm ≪≫ (((affineTilde Y).commShiftIso k).app _).symm) (hunit k)
  -- essential surjectivity: the counit of the derived Spec–Γ adjunction
  have hKq : AlgebraicGeometry.derivedQuasicoherent Γ(Y, ⊤) (ED.functor.obj K) :=
    isDQCoh_restrict Y.isoSpec.inv K hK
  have hco := AlgebraicGeometry.isIso_derivedTildeGlobalSectionsAdjunction_counit_app Γ(Y, ⊤)
    (ObjectProperty.FullSubcategory.mk _ hKq)
  have eK : (affineTilde Y).obj ((derivedGlobalSectionsOver
      (𝟙 (Spec Γ(Y, ⊤)))).obj (ED.functor.obj K)) ≅ K :=
    ED.inverse.mapIso (((derivedTildeCompι Γ(Y, ⊤)).app _).symm ≪≫
      @asIso _ _ _ _ _ hco) ≪≫ (ED.unitIso.app K).symm
  exact hisoY eK (property_of_devissage (affineTilde Y) T hΦsum htri hΦunit _)

end DCAG.DerivedQCoh

end
