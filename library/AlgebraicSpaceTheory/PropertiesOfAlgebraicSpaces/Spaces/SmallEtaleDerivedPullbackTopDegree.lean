/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackTopDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackEtale
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGEOfIsLESingle
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.TopDegreeBaseChange.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The top cohomology of a derived pullback of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces. For a module `M` on `Y` placed in degree `d`, the
degree-`d` cohomology of `Lf^*(M[-d])` is the inverse image `f^*M`; and for an object `K` of
`D(𝒪_Y)` with no cohomology above degree `d`, `H^d(Lf^*K) ≅ f^*H^d(K)`.

## Main results

* `AlgebraicGeometry.Space.homologySmallEtaleDerivedModulePullbackSingleMap` and
  `AlgebraicGeometry.Space.homologySmallEtaleDerivedModulePullbackTopDegreeMap`: the canonical maps
  `H^d(Lf^*(M[-d])) ⟶ f^*M` and `H^d(Lf^*K) ⟶ f^*H^d(K)`, from the comparison `Lf^* ⟶ f^*`, with
  their invertibility.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-! ### The canonical comparison maps -/

/-- The comparison `Lf^*(M[-d]) ⟶ (f^*M)[-d]` for a module `M` placed in degree `d`. -/
def smallEtaleDerivedToOrdinaryPullbackSingle (f : X ⟶ Y)
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (d : ℤ) :
    (smallEtaleDerivedModulePullback B S hS f).obj ((DerivedCategory.singleFunctor _ d).obj M) ⟶
      (DerivedCategory.singleFunctor _ d).obj ((modulePullback B S hS f).obj M) :=
  (smallEtaleDerivedModulePullback B S hS f).map
      ((DerivedCategory.singleFunctorIsoCompQh _ d).hom.app M) ≫
    (smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((HomotopyCategory.singleFunctor _ d).obj M) ≫
    DerivedCategory.Qh.map ((Functor.mapHomotopyCategorySingleFunctor
      (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
        (smallEtaleRingedToposHom B S hS f).toModulesHom) d).hom.app M) ≫
    (DerivedCategory.singleFunctorIsoCompQh _ d).inv.app _ ≫
    (DerivedCategory.singleFunctor _ d).map ((pullbackModulesIsoModulePullback B S hS f).hom.app M)

/-- The canonical map `H^d(Lf^*(M[-d])) ⟶ f^*M`: `smallEtaleDerivedToOrdinaryPullbackSingle` on
degree-`d` cohomology, followed by `H^d(N[-d]) ≅ N`. -/
def homologySmallEtaleDerivedModulePullbackSingleMap (f : X ⟶ Y)
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (d : ℤ) :
    (DerivedCategory.homologyFunctor _ d).obj
        ((smallEtaleDerivedModulePullback B S hS f).obj
          ((DerivedCategory.singleFunctor _ d).obj M)) ⟶ (modulePullback B S hS f).obj M :=
  (DerivedCategory.homologyFunctor _ d).map (smallEtaleDerivedToOrdinaryPullbackSingle f M d) ≫
    (DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso _ d).hom

/-- Every complex of `𝒪_Y`-modules with zero terms above `d` receives a quasi-isomorphism from a
complex of flat modules with zero terms above `d`. -/
theorem exists_quasiIso_isFlat_isStrictlyLE
    (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] :
    ∃ (F : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ)
      (s : F ⟶ P), QuasiIso s ∧ (∀ n, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
        (O := (smallEtaleRingedTopos B S hS Y).O) (F.X n)) ∧ F.IsStrictlyLE d := by
  let Pflat : ObjectProperty (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :=
    fun F ↦ AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) F
  have _ : Pflat.ContainsZero :=
    ⟨⟨⊥_ _, initialIsInitial.isZero, isFlat_of_isZero B S hS initialIsInitial.isZero⟩⟩
  have hcover (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :
      ∃ (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (_ : Pflat G)
        (g : G ⟶ F), Epi g :=
    have ⟨G, g, hG, hg⟩ := DCAG.SheafOfModules.FlatCover.exists_epi_from_isFlat_ofSize
      (smallEtaleRingedTopos B S hS Y).O F
    ⟨G, hG, g, hg⟩
  obtain ⟨F, s, -, hs, hFflat, hFLE⟩ := (CochainComplex.exists_quasiIso_prop Pflat hcover d).1 P
  exact ⟨F, s, hs, hFflat, hFLE⟩

open DCAG.AlgebraicGeometry.TopDegreeBaseChange in
/-- The inverse image of a quasi-isomorphism between complexes with zero terms above `d` is an
isomorphism on degree-`d` cohomology. -/
theorem isIso_homologyFunctor_map_smallEtaleModulePullbackOnHomotopy_map (f : X ⟶ Y)
    {F P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ}
    (s : F ⟶ P) [QuasiIso s] (d : ℤ) (hF : F.IsStrictlyLE d) (hP : P.IsStrictlyLE d) :
    IsIso ((DerivedCategory.homologyFunctor _ d).map
      ((smallEtaleModulePullbackOnHomotopy B S hS f).map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) := by
  let G := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f).toModulesHom
  have := RingedToposHom.pullbackModules_preservesFiniteColimits (smallEtaleRingedToposHom B S hS f)
  exact isIso_homologyFunctor_map_Qh_map_quotient_map_of_isIso_homologyMap
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map s) d
    (isIso_homologyMap_map_of_isStrictlyLE G s d
      hF hP ((quasiIsoAt_iff_isIso_homologyMap s d).1 inferInstance))

/-- The comparison `Lf^*(Q P) ⟶ Q(f^*P)` is an isomorphism on degree-`d` cohomology for every
complex `P` with zero terms above `d`. -/
theorem isIso_homologyFunctor_map_smallEtaleDerivedModulePullbackComparison_app (f : X ⟶ Y)
    (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) (d : ℤ)
    (hP : P.IsStrictlyLE d) :
    IsIso ((DerivedCategory.homologyFunctor _ d).map
      ((smallEtaleDerivedModulePullbackComparison B S hS f).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj P))) := by
  obtain ⟨F, s, hs, hFflat, hFLE⟩ := exists_quasiIso_isFlat_isStrictlyLE P d
  have := isIso_smallEtaleDerivedModulePullbackComparison_app B S hS f _
    (smallEtaleModuleKFlat_of_isStrictlyLE B S hS Y F d hFflat)
  have := isIso_homologyFunctor_map_smallEtaleModulePullbackOnHomotopy_map f s d hFLE hP
  have hQs := DCAG.AlgebraicGeometry.TopDegreeBaseChange.isIso_Qh_map_quotient_map s hs
  have hLs : IsIso ((DerivedCategory.homologyFunctor _ d).map
      ((DerivedCategory.Qh ⋙ smallEtaleDerivedModulePullback B S hS f).map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) :=
    ((smallEtaleDerivedModulePullback B S hS f ⋙ DerivedCategory.homologyFunctor _ d).mapIso
      (@asIso _ _ _ _ _ hQs)).isIso_hom
  have hRHS : IsIso ((DerivedCategory.homologyFunctor _ d).map
      ((smallEtaleDerivedModulePullbackComparison B S hS f).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj F) ≫
        (smallEtaleModulePullbackOnHomotopy B S hS f).map
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) := by
    rw [Functor.map_comp]
    infer_instance
  rw [← (smallEtaleDerivedModulePullbackComparison B S hS f).naturality, Functor.map_comp] at hRHS
  exact IsIso.of_isIso_comp_left ((DerivedCategory.homologyFunctor _ d).map
    ((DerivedCategory.Qh ⋙ smallEtaleDerivedModulePullback B S hS f).map
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) _

/-- `H^d(Lf^*(M[-d])) = f^*M`: the canonical map `homologySmallEtaleDerivedModulePullbackSingleMap`
is an isomorphism. -/
theorem isIso_homologySmallEtaleDerivedModulePullbackSingleMap (f : X ⟶ Y)
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (d : ℤ) :
    IsIso (homologySmallEtaleDerivedModulePullbackSingleMap f M d) := by
  have hcomp : IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) d).map
      ((smallEtaleDerivedModulePullbackComparison B S hS f).app
        ((HomotopyCategory.singleFunctor
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) d).obj M))) :=
    isIso_homologyFunctor_map_smallEtaleDerivedModulePullbackComparison_app f
      ((CochainComplex.singleFunctor _ d).obj M) d inferInstance
  rw [homologySmallEtaleDerivedModulePullbackSingleMap, smallEtaleDerivedToOrdinaryPullbackSingle]
  refine IsIso.comp_isIso' ?_ (Iso.isIso_hom _)
  rw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hcomp
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) d).mapIso
      (DerivedCategory.Qh.mapIso ((Functor.mapHomotopyCategorySingleFunctor
        (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
          (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
          (smallEtaleRingedToposHom B S hS f).toModulesHom) d).app M) ≪≫
        ((DerivedCategory.singleFunctorIsoCompQh _ d).app _).symm ≪≫
        (DerivedCategory.singleFunctor _ d).mapIso
          ((pullbackModulesIsoModulePullback B S hS f).app M))).isIso_hom)

/-- The canonical map `H^d(Lf^*K) ⟶ f^*H^d(K)` for an object `K` of `D(𝒪_Y)` with no cohomology
above degree `d`: `H^d` of `Lf^*` of the truncation `K ⟶ τ^{≥d}K = H^d(K)[-d]`, followed by
`homologySmallEtaleDerivedModulePullbackSingleMap`. -/
def homologySmallEtaleDerivedModulePullbackTopDegreeMap (f : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) (d : ℤ)
    (hK : K.IsLE d) :
    (DerivedCategory.homologyFunctor _ d).obj ((smallEtaleDerivedModulePullback B S hS f).obj K) ⟶
      (modulePullback B S hS f).obj ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) d).obj K) :=
  (DerivedCategory.homologyFunctor _ d).map ((smallEtaleDerivedModulePullback B S hS f).map
      ((DerivedCategory.TStructure.t.truncGEπ d).app K ≫
        (DCAG.AlgebraicGeometry.TopDegreeBaseChange.truncGEIsoSingleHomology K d hK).hom)) ≫
    homologySmallEtaleDerivedModulePullbackSingleMap f _ d

/-- `H^d(Lf^*K) = f^*H^d(K)` for `K` with no cohomology above `d`: the canonical map
`homologySmallEtaleDerivedModulePullbackTopDegreeMap` is an isomorphism. -/
theorem isIso_homologySmallEtaleDerivedModulePullbackTopDegreeMap (f : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) (d : ℤ)
    (hK : K.IsLE d) :
    IsIso (homologySmallEtaleDerivedModulePullbackTopDegreeMap f K d hK) := by
  have := DCAG.TopDegreeComparison.isIso_homologyMap_map_truncGEπ_app
    (smallEtaleDerivedModulePullback B S hS f)
    (fun E n hE ↦ isLE_smallEtaleDerivedModulePullback_obj f E n hE) K d d le_rfl
  have := isIso_homologySmallEtaleDerivedModulePullbackSingleMap f
    ((DerivedCategory.homologyFunctor _ d).obj K) d
  rw [homologySmallEtaleDerivedModulePullbackTopDegreeMap]
  refine IsIso.comp_isIso' ?_ inferInstance
  rw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' inferInstance inferInstance

end AlgebraicGeometry.Space
