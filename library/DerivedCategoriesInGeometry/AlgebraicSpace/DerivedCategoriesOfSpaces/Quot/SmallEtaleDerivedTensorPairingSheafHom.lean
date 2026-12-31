/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/SmallEtaleDerivedTensorPairingSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ToposPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTensorComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompAgreement
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineChartwiseBaseChangeTensorRight
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackRightUnitor
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout

/-!
# The derived pullback and the unit of the derived tensor product

For a morphism `h : X' ⟶ X` of algebraic spaces the isomorphism `Lh^*(K ⊗ L) ≅ Lh^* K ⊗ Lh^* L` is
compatible with the isomorphisms `K ⊗ 𝒪_X ≅ K` and `K ≅ 𝒪_X ⊗ K`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedTensorStructureIso`: the isomorphism `K ≅ 𝒪_X ⊗ K`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_hom_app_structureDerived`: the
  compatibility with `K ⊗ 𝒪_X ≅ K`.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_structureIso`: the compatibility with
  `K ≅ 𝒪_X ⊗ K`.

## References

* [Stacks Project, Tag 08JY](https://stacks.math.columbia.edu/tag/08JY)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D]

/-- Let `μ : F(A ⊗ B) ≅ F A ⊗ F B` be compatible with the braidings and, through `u : F O_C ≅ O_D`,
with the right units. Then `μ` and `u` are compatible with the isomorphisms `K ≅ O_C ⊗ K` and `F K ≅
O_D ⊗ F K`. -/
theorem map_unitBraiding_comp_tensorComparison (TC : C ⥤ C ⥤ C) (TD : D ⥤ D ⥤ D) {F : C ⥤ D}
    (μ : Functor.uncurry.obj TC ⋙ F ≅ F.prod F ⋙ Functor.uncurry.obj TD) {OC : C} {OD : D}
    (u : F.obj OC ≅ OD) (ρC : TC.flip.obj OC ≅ 𝟭 C) (ρD : TD.flip.obj OD ≅ 𝟭 D)
    (βC : ∀ A B : C, (TC.obj A).obj B ≅ (TC.obj B).obj A)
    (βD : ∀ A B : D, (TD.obj A).obj B ≅ (TD.obj B).obj A)
    (hρ : ∀ E : C, μ.hom.app (E, OC) ≫ (TD.obj (F.obj E)).map u.hom ≫ ρD.hom.app (F.obj E) =
      F.map (ρC.hom.app E))
    (hβ : ∀ A B : C, F.map (βC A B).hom ≫ μ.hom.app (B, A) =
      μ.hom.app (A, B) ≫ (βD (F.obj A) (F.obj B)).hom)
    (hβD : ∀ (A : D) {B B' : D} (b : B ⟶ B'),
      (TD.obj A).map b ≫ (βD A B').hom = (βD A B).hom ≫ (TD.map b).app A)
    (K : C) :
    F.map (ρC.inv.app K ≫ (βC K OC).hom) ≫ μ.hom.app (OC, K) ≫ (TD.map u.hom).app (F.obj K) =
      ρD.inv.app (F.obj K) ≫ (βD (F.obj K) OD).hom := by
  have hX : μ.hom.app (K, OC) ≫ (TD.obj (F.obj K)).map u.hom =
      F.map (ρC.hom.app K) ≫ ρD.inv.app (F.obj K) := by
    rw [← hρ K, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
    exact congrArg (fun t => μ.hom.app (K, OC) ≫ t)
      (Category.comp_id ((TD.obj (F.obj K)).map u.hom)).symm
  rw [F.map_comp, Category.assoc, reassoc_of% (hβ K OC), ← hβD, reassoc_of% hX,
    ← F.map_comp_assoc, Iso.inv_hom_id_app, F.map_id, Category.id_comp]

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X X' : AlgebraicSpaces B S hS}

/-- The isomorphism `K ≅ 𝒪_X ⊗ K` on an algebraic space, the inverse of `K ⊗ 𝒪_X ≅ K` followed by
the braiding. -/
def smallEtaleDerivedTensorStructureIso (X : AlgebraicSpaces B S hS) (K : toposDerived B S hS X) :
    K ≅ ((smallEtaleDerivedTensor B S hS X).obj (structureDerived X)).obj K :=
  ((smallEtaleDerivedTensorProduct B S hS X).unitNatIso.app K).symm ≪≫
    (smallEtaleDerivedTensorProduct B S hS X).braiding K (structureDerived X)

/-- Let `h : X' ⟶ X` be a morphism of algebraic spaces. The isomorphism `Lh^*(E ⊗ 𝒪_X) ≅ Lh^* E ⊗
Lh^* 𝒪_X`, followed by `Lh^* 𝒪_X ≅ 𝒪_{X'}` and `Lh^* E ⊗ 𝒪_{X'} ≅ Lh^* E`, is `Lh^*` of `E ⊗ 𝒪_X ≅
E`. -/
theorem smallEtaleDerivedPullbackTensorIso_hom_app_structureDerived (h : X' ⟶ X)
    (E : toposDerived B S hS X) :
    (smallEtaleDerivedPullbackTensorIso h).hom.app (E, structureDerived X) ≫
        ((smallEtaleDerivedTensor B S hS X').obj
          ((smallEtaleDerivedModulePullback B S hS h).obj E)).map
            (smallEtaleDerivedModulePullbackUnitIso h).hom ≫
        (smallEtaleDerivedTensorProduct B S hS X').unitNatIso.hom.app
          ((smallEtaleDerivedModulePullback B S hS h).obj E) =
      (smallEtaleDerivedModulePullback B S hS h).map
        ((smallEtaleDerivedTensorProduct B S hS X).unitNatIso.hom.app E) :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_hom_app_unit
    (smallEtaleRingedToposHom B S hS h) (smallEtaleDerivedTensorProduct B S hS X')
    (smallEtaleDerivedTensorProduct B S hS X) E

/-- Let `h : X' ⟶ X` be a morphism of algebraic spaces. The pullback `Lh^*` of `K ≅ 𝒪_X ⊗ K`,
followed by `Lh^*(𝒪_X ⊗ K) ≅ Lh^* 𝒪_X ⊗ Lh^* K` and `Lh^* 𝒪_X ≅ 𝒪_{X'}`, is `Lh^* K ≅ 𝒪_{X'} ⊗ Lh^*
K`. -/
theorem smallEtaleDerivedPullbackTensorIso_structureIso (h : X' ⟶ X) (K : toposDerived B S hS X) :
    (smallEtaleDerivedModulePullback B S hS h).map (smallEtaleDerivedTensorStructureIso X K).hom ≫
        (smallEtaleDerivedPullbackTensorIso h).hom.app (structureDerived X, K) ≫
        ((smallEtaleDerivedTensor B S hS X').map
          (smallEtaleDerivedModulePullbackUnitIso h).hom).app
            ((smallEtaleDerivedModulePullback B S hS h).obj K) =
      (smallEtaleDerivedTensorStructureIso X'
        ((smallEtaleDerivedModulePullback B S hS h).obj K)).hom :=
  Functor.map_unitBraiding_comp_tensorComparison _ _ (smallEtaleDerivedPullbackTensorIso h)
    (smallEtaleDerivedModulePullbackUnitIso h) (smallEtaleDerivedTensorProduct B S hS X).unitNatIso
    (smallEtaleDerivedTensorProduct B S hS X').unitNatIso
    (smallEtaleDerivedTensorProduct B S hS X).braiding
    (smallEtaleDerivedTensorProduct B S hS X').braiding
    (smallEtaleDerivedPullbackTensorIso_hom_app_structureDerived h)
    (smallEtaleDerivedPullbackTensorIso_braiding h)
    (fun A _ _ b => (smallEtaleDerivedTensorProduct B S hS X').braiding_hom_naturality_right A b) K

end AlgebraicGeometry.Space

end
