/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/CoherentSheafCycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedInjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified

/-!
# Geometric stalks of short exact sequences of modules

Let `x̄` be a geometric point of an algebraic space `X`.  The map of stalks at `x̄` given by a map
of modules on `X` is linear over the étale local ring.  It is surjective for an epimorphism, and
injective for the first map of a short exact sequence.

## Main results

* `AlgebraicGeometry.Space.geometricModuleStalkMap_smul`: the map of stalks is linear.
* `AlgebraicGeometry.Space.injective_geometricModuleStalkMap_f_of_shortExact`,
  `AlgebraicGeometry.Space.surjective_geometricModuleStalkMap_of_epi`: the other two statements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 05VQ
-/

@[expose] public noncomputable section

open CategoryTheory

universe u m v w t

namespace DCAG

section ModuleStalkLinearity

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-- The map of stalks at a point of a site given by a map of sheaves of modules is linear over the
stalk of the sheaf of rings. -/
theorem moduleStalkLargeAddMap_smul {F₁ F₂ : SheafOfModules.{m} (commRingSheafToRingSheaf O)}
    (α : F₁ ⟶ F₂) (r : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj)
    (z : moduleStalkLarge.{m} p O F₁) :
    moduleStalkLargeAddMap p O α (r • z) = r • moduleStalkLargeAddMap p O α z := by
  refine semilinear_of_semilinear_moduleStalkLargeGerm p O F₁
    (RingHom.id _) (moduleStalkLargeAddMap p O α) ?_ r z
  intro U y a s
  rw [← moduleStalkLargeGerm_smul, moduleStalkLargeAddMap_germ, map_smul,
    moduleStalkLargeGerm_smul, moduleStalkLargeAddMap_germ, RingHom.id_apply]

end ModuleStalkLinearity

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)

/-- The map of geometric stalks, on the image of an element of the stalk before the extension of
scalars. -/
theorem geometricModuleStalkMap_addEquiv {F G : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ G)
    (w : DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O F) :
    geometricModuleStalkMap B S hS X x φ (geometricModuleStalkAddEquiv B S hS X x F w) =
      geometricModuleStalkAddEquiv B S hS X x G
        (DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
          (smallEtaleRingedTopos B S hS X).O φ w) :=
  congrArg (fun z ↦ geometricModuleStalkAddEquiv B S hS X x G
      (DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O φ z))
    ((geometricModuleStalkAddEquiv B S hS X x F).symm_apply_apply w)

/-- The map of geometric stalks given by a map of modules is linear over the étale local ring. -/
theorem geometricModuleStalkMap_smul {F G : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ G)
    (r : etaleLocalRing B S hS X.1 x) (z : geometricModuleStalk B S hS X x F) :
    geometricModuleStalkMap B S hS X x φ (r • z) =
      r • geometricModuleStalkMap B S hS X x φ z := by
  obtain ⟨w, rfl⟩ := (geometricModuleStalkAddEquiv B S hS X x F).surjective z
  obtain ⟨c, rfl⟩ := (pointStalkRingEquiv B S hS X x).surjective r
  calc geometricModuleStalkMap B S hS X x φ
        (pointStalkRingEquiv B S hS X x c • geometricModuleStalkAddEquiv B S hS X x F w)
      = geometricModuleStalkMap B S hS X x φ
          (geometricModuleStalkAddEquiv B S hS X x F (c • w)) :=
        congrArg (geometricModuleStalkMap B S hS X x φ)
          (geometricModuleStalkAddEquiv_smul B S hS X x F c w).symm
    _ = geometricModuleStalkAddEquiv B S hS X x G
          (DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O φ (c • w)) :=
        geometricModuleStalkMap_addEquiv B S hS X x φ (c • w)
    _ = geometricModuleStalkAddEquiv B S hS X x G
          (c • DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O φ w) :=
        congrArg (geometricModuleStalkAddEquiv B S hS X x G)
          (DCAG.moduleStalkLargeAddMap_smul (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O φ c w)
    _ = pointStalkRingEquiv B S hS X x c •
          geometricModuleStalkAddEquiv B S hS X x G
            (DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
              (smallEtaleRingedTopos B S hS X).O φ w) :=
        geometricModuleStalkAddEquiv_smul B S hS X x G c _
    _ = pointStalkRingEquiv B S hS X x c •
          geometricModuleStalkMap B S hS X x φ (geometricModuleStalkAddEquiv B S hS X x F w) :=
        congrArg (fun y ↦ pointStalkRingEquiv B S hS X x c • y)
          (geometricModuleStalkMap_addEquiv B S hS X x φ w).symm

/-- A map of modules on an algebraic space that is a monomorphism and an epimorphism is an
isomorphism. -/
theorem balanced_modules : Balanced (Modules.{u, u} B S hS X.1 X.2) := by
  let : Abelian (Modules.{u, u} B S hS X.1 X.2) :=
    @SheafOfModules.instAbelian _ _ _ _ (smallEtaleRingedSite_hasSheafify B S hS X.1 X.2)
      (smallEtaleRingedSite_wEqualsLocallyBijective B S hS X.1 X.2)
  exact DCAG.SheafOfModules.ImageSubsheaf.balanced_of_abelian

/-- The first map of a short exact sequence of modules on an algebraic space is injective on
geometric stalks. -/
theorem injective_geometricModuleStalkMap_f_of_shortExact
    (σ : ShortComplex (Modules.{u, u} B S hS X.1 X.2)) (hσ : σ.ShortExact) :
    Function.Injective (geometricModuleStalkMap B S hS X x σ.f) := by
  have := balanced_modules B S hS X
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨N, s, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x σ.X₁ z
  rw [geometricModuleStalkMap_germ] at hz
  obtain ⟨M, g, hg⟩ := (geometricModuleStalkGerm_eq_zero_iff B S hS X x σ.X₂ N _).mp hz
  refine (geometricModuleStalkGerm_eq_zero_iff B S hS X x σ.X₁ N s).mpr ⟨M, g, ?_⟩
  refine SheafOfModules.injective_f_val_app_of_shortExact hσ (Opposite.op M.chart) ?_
  refine Eq.trans ((PresheafOfModules.naturality_apply σ.f.val g.hom.op s).trans hg) ?_
  exact (map_zero (ConcreteCategory.hom (σ.f.val.app (Opposite.op M.chart)))).symm

/-- An epimorphism of modules on an algebraic space is surjective on geometric stalks. -/
theorem surjective_geometricModuleStalkMap_of_epi {F G : Modules.{u, u} B S hS X.1 X.2}
    (φ : F ⟶ G) [Epi φ] :
    Function.Surjective (geometricModuleStalkMap B S hS X x φ) := by
  intro z
  obtain ⟨N, t, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x G z
  have hmem : Presheaf.imageSieve ((PresheafOfModules.toPresheaf
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O)).obj).map φ.val) t ∈
      SmallEtale.topology B S hS X.1 N.chart :=
    DCAG.SheafOfModules.EpiMono.imageSieve_mem_of_epi φ t
  obtain ⟨V, g, ⟨s, hs⟩, y, hy⟩ := (etaleSitePoint B S hS X.1 x X.2).jointly_surjective _ hmem
    ⟨N.point, N.point_comp⟩
  refine ⟨geometricModuleStalkGerm B S hS X x F ⟨V, y.1, y.2⟩ s, ?_⟩
  refine Eq.trans (geometricModuleStalkMap_germ B S hS X x φ ⟨V, y.1, y.2⟩ s) ?_
  refine Eq.trans (congrArg (geometricModuleStalkGerm B S hS X x G ⟨V, y.1, y.2⟩) hs) ?_
  exact geometricModuleStalkGerm_map B S hS X x G
    (⟨g, congrArg Subtype.val hy⟩ : (⟨V, y.1, y.2⟩ : SmallEtaleNeighborhood x) ⟶ N) t

end AlgebraicGeometry.Space

end
