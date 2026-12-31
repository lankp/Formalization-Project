/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/FpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringAtlas
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FpqcCoverings
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AlgebraicGeometry.Spaces.PseudoCoherent.EtaleLocality
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackComputation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariski
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.FpqcDescentKFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackData

/-!
# Pseudo-coherence descends along fpqc coverings of algebraic spaces

Let `{X_i ⟶ X}` be an fpqc covering of algebraic spaces, `E` in `D_QCoh(𝒪_X)` and `m` an integer.
Then `E` is `m`-pseudo-coherent if and only if its derived pullbacks to all `X_i` are. The condition
is étale local, so the statement reduces to schemes.

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentFrom_smallEtaleDerivedModulePullback`: the derived
  pullback preserves `m`-pseudo-coherence.
* `AlgebraicGeometry.Space.isPseudoCoherentFrom_of_isFpqcCovering_representable`: descent along an
  fpqc covering by schemes.
* `AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering`: the
  theorem.

## References

* [Stacks Project, Tag 0DL1](https://stacks.math.columbia.edu/tag/0DL1)
* [Stacks Project, Tag 09UE](https://stacks.math.columbia.edu/tag/09UE)
* [Stacks Project, Tag 09U7](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks Project, Tag 08H4](https://stacks.math.columbia.edu/tag/08H4)
* [Stacks Project, Tag 0419](https://stacks.math.columbia.edu/tag/0419)
* [Stacks Project, Tag 03MS](https://stacks.math.columbia.edu/tag/03MS)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe d u v

namespace AlgebraicGeometry.Space

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Representatives -/

/-- The restriction to an étale chart preserves finite limits. -/
local instance overFunctorPreservesFiniteLimits (X : AlgebraicSpaces B S hS)
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    PreservesFiniteLimits (SheafOfModules.overFunctor.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) U) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits U

/-- The restriction to an étale chart preserves finite colimits. -/
local instance overFunctorPreservesFiniteColimits (X : AlgebraicSpaces B S hS)
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    PreservesFiniteColimits (SheafOfModules.overFunctor.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) U) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits U

/-- An object of `D(𝒪_X)` is `m`-pseudo-coherent if and only if a complex that represents it is. -/
private theorem isPseudoCoherentFrom_iff_of_iso {X : AlgebraicSpaces B S hS}
    [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)]
    {K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ}
    {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (e : DerivedCategory.Q.obj K ≅ E)
    (m : ℤ) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m ↔
      RingedSite.IsPseudoCoherentComplexFrom.{u + 1, u, u, u}
        (smallEtaleRingedSite B S hS X.1 X.2) K m :=
  RingedSite.isPseudoCoherentFrom_iff_isPseudoCoherentComplexFrom _ m e

/-- Isomorphic objects of `D(𝒪_X)` are `m`-pseudo-coherent together. -/
private theorem isPseudoCoherentFrom_of_iso {X : AlgebraicSpaces B S hS}
    [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)]
    {E E' : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} {m : ℤ}
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m) (e : E ≅ E') :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E' m :=
  RingedSite.isPseudoCoherentFrom_of_iso _ m h e.symm

/-- Let `K` be a complex on a scheme and `ε` the morphism from the small étale to the Zariski site.
Then `ε^* K` is `m`-pseudo-coherent if and only if `K` is. -/
theorem isPseudoCoherentFrom_representedAssociatedModule_iff (T : BigFppfOver B S hS)
    [HasDerivedCategory.{d}
      (Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))]
    (K : CochainComplex ((BigFppfOver.toScheme B S hS).obj T).Modules ℤ) (m : ℤ) :
    (smallEtaleRingedSite B S hS (yoneda.obj T)
      (isAlgebraicSpace_yoneda B S hS T)).IsPseudoCoherentFrom
        (DerivedCategory.Q.obj (((representedAssociatedModule B S hS T
          (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
        m ↔
      AlgebraicGeometry.RingedSpace.IsPseudoCoherentComplexFrom
        (X := ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace) K m :=
  (isPseudoCoherentFrom_iff_of_iso B S hS
    (X := ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) (Iso.refl _) m).trans
    (isPseudoCoherentComplexFrom_representedAssociatedModule_iff B S hS T K m)

/-! The rest of the file uses the derived pullback
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback` ([Stacks, Tag 06YY]) and the functor
`AlgebraicGeometry.Space.representedDerivedAssociatedModule` from the derived category of a scheme
`T` to that of the algebraic space represented by `T`, which associates to a module its module on
the small étale site ([Stacks, Tag 071Q]).  Both are constructed at the standard derived categories.
-/

section StandardModel

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived pullbacks along equal morphisms are isomorphic. -/
private theorem nonempty_smallEtaleDerivedModulePullback_iso_of_eq {X Y : AlgebraicSpaces B S hS}
    {a b : X ⟶ Y} (h : a = b) (E : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) :
    Nonempty ((smallEtaleDerivedModulePullback B S hS a).obj E ≅
      (smallEtaleDerivedModulePullback B S hS b).obj E) := by
  subst h
  exact ⟨Iso.refl _⟩

/-! ### Étale locality -/

/-- The derived pullback along an étale morphism preserves `m`-pseudo-coherence. -/
theorem isPseudoCoherentFrom_smallEtaleDerivedModulePullback_of_isEtale
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherentFrom
      ((smallEtaleDerivedModulePullback B S hS f).obj E) m := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := hE
  obtain ⟨e⟩ := nonempty_smallEtaleDerivedModulePullback_iso_etaleModulePullback B S hS f hf K
  let e' := e.symm ≪≫ (smallEtaleDerivedModulePullback B S hS f).mapIso eK
  exact (isPseudoCoherentFrom_iff_of_iso B S hS e' m).2
    (isPseudoCoherentComplexFrom_etaleModulePullback B S hS f hf K m hK)

/-- Let `E` be in `D(𝒪_X)`. If every étale chart of `X` has a covering by charts `V` such that the
derived pullback of `E` to `V` is `m`-pseudo-coherent, then `E` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_charts {X : AlgebraicSpaces B S hS}
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (m : ℤ)
    (h : ∀ U : (smallEtaleRingedSite B S hS X.1 X.2).C, ∃ T : Presieve U,
      Sieve.generate T ∈ (smallEtaleRingedSite B S hS X.1 X.2).J U ∧
        ∀ ⦃V : (smallEtaleRingedSite B S hS X.1 X.2).C⦄ (f : V ⟶ U), T f →
          (smallEtaleRingedSite B S hS (chartSpace B S hS X V).1
              (chartSpace B S hS X V).2).IsPseudoCoherentFrom
            ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E) m) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m := by
  let K := DerivedCategory.Q.objPreimage E
  let eK : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  refine (isPseudoCoherentFrom_iff_of_iso B S hS eK m).2
    (isPseudoCoherentComplexFrom_of_charts B S hS K m fun U => ?_)
  obtain ⟨T, hT, hdata⟩ := h U
  refine ⟨T, hT, fun V f hf => ?_⟩
  obtain ⟨e⟩ := nonempty_smallEtaleDerivedModulePullback_iso_etaleModulePullback B S hS
    (chartToSpace B S hS X V) (isEtale_chartToSpace B S hS X V) K
  exact (isPseudoCoherentFrom_iff_of_iso B S hS e.symm m).1
    (isPseudoCoherentFrom_of_iso B S hS (hdata f hf)
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).mapIso eK.symm))

/-- Let `a ≫ f = b ≫ g`. If `Lb^* Lg^* E` is `m`-pseudo-coherent, then so is `La^* Lf^* E`. -/
private theorem isPseudoCoherentFrom_derivedPullback_of_comp_eq {X Y Z W : AlgebraicSpaces B S hS}
    {a : W ⟶ Y} {f : Y ⟶ X} {b : W ⟶ Z} {g : Z ⟶ X} (h : a ≫ f = b ≫ g)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) {m : ℤ}
    (h₁ : (smallEtaleRingedSite B S hS W.1 W.2).IsPseudoCoherentFrom
      ((smallEtaleDerivedModulePullback B S hS b).obj
        ((smallEtaleDerivedModulePullback B S hS g).obj E)) m) :
    (smallEtaleRingedSite B S hS W.1 W.2).IsPseudoCoherentFrom
      ((smallEtaleDerivedModulePullback B S hS a).obj
        ((smallEtaleDerivedModulePullback B S hS f).obj E)) m := by
  obtain ⟨e⟩ := nonempty_smallEtaleDerivedModulePullback_iso_of_eq B S hS h.symm E
  exact isPseudoCoherentFrom_of_iso B S hS h₁
    ((((smallEtaleDerivedPullbackData B S hS).compIso b g).app E).symm ≪≫ e ≪≫
      ((smallEtaleDerivedPullbackData B S hS).compIso a f).app E)

/-! ### Schemes -/

/-- Every object of `D_QCoh` of the algebraic space of a scheme `T` is `ε^* K` for a K-flat complex
`K` on `T` with flat terms and quasi-coherent cohomology. -/
theorem exists_kFlatComplex_representedAssociatedModule_iso (T : BigFppfOver B S hS)
    (G : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)))
    (hG : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj T)
          (isAlgebraicSpace_yoneda B S hS T)).O))) G) :
    ∃ K : CochainComplex (SheafOfModules.{u}
        (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace)) ℤ,
      DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex
          ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace K ∧
        (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
          (O := ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace.sheaf) (K.X i)) ∧
        (∀ i : ℤ, (K.homology i).IsQuasicoherent) ∧
        Nonempty (DerivedCategory.Q.obj (((representedAssociatedModule B S hS T
          (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
            G) := by
  obtain ⟨ω, hω, ⟨eω⟩⟩ := exists_representedDerivedAssociatedModule_iso B S hS T G hG
  obtain ⟨K, k, hK, hKf, hk, -⟩ := DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution
    ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace (DerivedCategory.Q.objPreimage ω)
  have := hk
  let eK : DerivedCategory.Q.obj K ≅ ω :=
    asIso (DerivedCategory.Q.map k) ≪≫ DerivedCategory.Q.objObjPreimageIso ω
  refine ⟨K, hK, hKf, fun i => (SheafOfModules.isQuasicoherent _).prop_of_iso
    (((DerivedCategory.homologyFunctor _ i).mapIso eK).symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app K) (hω i), ⟨?_⟩⟩
  exact ((representedAssociatedModule B S hS T
      (isAlgebraicSpace_yoneda B S hS T)).mapDerivedCategoryFactors.app K).symm ≪≫
    (representedDerivedAssociatedModule B S hS T).mapIso eK ≪≫ eω

/-- The derived pullback along a morphism of schemes preserves `m`-pseudo-coherence of objects of
`D_QCoh` on the small étale sites. -/
theorem isPseudoCoherentFrom_derivedPullback_representedSpaceMap {T' T : BigFppfOver B S hS}
    (q : T' ⟶ T)
    (G : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)))
    (hG : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj T)
          (isAlgebraicSpace_yoneda B S hS T)).O))) G) (m : ℤ)
    (h : (smallEtaleRingedSite B S hS (yoneda.obj T)
      (isAlgebraicSpace_yoneda B S hS T)).IsPseudoCoherentFrom G m) :
    haveI := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
      (representedSpaceMap B S hS q)
    (smallEtaleRingedSite B S hS (yoneda.obj T')
      (isAlgebraicSpace_yoneda B S hS T')).IsPseudoCoherentFrom
        ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS q)).obj G) m := by
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (representedSpaceMap B S hS q)
  obtain ⟨K, hK, hKf, -, ⟨eG⟩⟩ := exists_kFlatComplex_representedAssociatedModule_iso B S hS T G hG
  let r := ((BigFppfOver.toScheme B S hS).map q).toLRSHom.toShHom
  have h₁ := (isPseudoCoherentFrom_representedAssociatedModule_iff B S hS T K m).1
    (isPseudoCoherentFrom_of_iso B S hS (X := ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)
      h eG.symm)
  have h₂ := RingedSpace.KFlatDerivedPullback.isPseudoCoherentFrom_derivedPullback r
    (DerivedCategory.Q.obj K) m ⟨K, h₁, ⟨Iso.refl _⟩⟩
  have h₃ := RingedSpace.isPseudoCoherentComplexFrom_of_iso _ m h₂ _
    (DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat r K hK).symm
  have h₄ := (isPseudoCoherentFrom_representedAssociatedModule_iff B S hS T' _ m).2 h₃
  obtain ⟨e⟩ := nonempty_smallEtaleDerivedModulePullback_representedAssociatedModule_iso B S hS q
    K hK hKf
  exact isPseudoCoherentFrom_of_iso B S hS (X := ⟨yoneda.obj T', isAlgebraicSpace_yoneda B S hS T'⟩)
    (isPseudoCoherentFrom_of_iso B S hS (X := ⟨yoneda.obj T', isAlgebraicSpace_yoneda B S hS T'⟩)
      h₄ e.symm)
    ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS q)).mapIso eG)

/-! ### The derived pullback -/

/-- Let `f : Y ⟶ X` be a morphism of algebraic spaces, `E` in `D_QCoh(𝒪_X)` and `W ⟶ V` a square of
affine étale charts over `f`. If `E` is `m`-pseudo-coherent, then so is the derived pullback of
`Lf^* E` to `W`. -/
private theorem isPseudoCoherentFrom_derivedPullback_of_hasAffineChartDiagram
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) E)
    (m : ℤ) (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m)
    (W : (smallEtaleRingedSite B S hS Y.1 Y.2).C) (hW : HasAffineChartDiagram B S hS f W) :
    (smallEtaleRingedSite B S hS (chartSpace B S hS Y W).1
      (chartSpace B S hS Y W).2).IsPseudoCoherentFrom
        ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS Y W)).obj
          ((smallEtaleDerivedModulePullback B S hS f).obj E)) m := by
  obtain ⟨-, V, q, hq, -⟩ := hW
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (representedSpaceMap B S hS q)
  have hfac : chartToSpace B S hS Y W ≫ f =
      representedSpaceMap B S hS q ≫ chartToSpace B S hS X V :=
    (chartSpaceMapOver_comp_chartToSpace B S hS f q hq).symm
  have hG := isPseudoCoherentFrom_smallEtaleDerivedModulePullback_of_isEtale B S hS _
    (isEtale_chartToSpace B S hS X V) E m h
  have hGq := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS
    (chartToSpace B S hS X V) E hE
  exact isPseudoCoherentFrom_derivedPullback_of_comp_eq B S hS hfac E
    (isPseudoCoherentFrom_derivedPullback_representedSpaceMap B S hS q _ hGq m hG)

/-- Let `f : Y ⟶ X` be a morphism of algebraic spaces and `E` in `D_QCoh(𝒪_X)`. If `E` is
`m`-pseudo-coherent, then so is `Lf^* E`. -/
theorem isPseudoCoherentFrom_smallEtaleDerivedModulePullback {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) E)
    (m : ℤ) (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherentFrom
      ((smallEtaleDerivedModulePullback B S hS f).obj E) m := by
  refine isPseudoCoherentFrom_of_charts B S hS _ m fun U =>
    ⟨fun Z _ => ∃ i, Nonempty (Z ⟶ affineChartDiagramCharts B S hS f i), ?_, ?_⟩
  · exact (smallEtaleRingedSite B S hS Y.1 Y.2).J.superset_covering
      (fun _ g hg => ⟨_, 𝟙 _, g, hg, Category.id_comp g⟩)
      (coversTop_affineChartDiagramCharts B S hS f U)
  · rintro V a ⟨⟨W, hW⟩, ⟨b⟩⟩
    have h₁ := isPseudoCoherentFrom_smallEtaleDerivedModulePullback_of_isEtale B S hS
      (chartMap B S hS Y b) (isEtale_chartMap B S hS Y b) _ m
      (isPseudoCoherentFrom_derivedPullback_of_hasAffineChartDiagram B S hS f E hE m h W hW)
    obtain ⟨e⟩ := nonempty_smallEtaleDerivedModulePullback_iso_of_eq B S hS
      (chartMap_comp_chartToSpace B S hS Y b) ((smallEtaleDerivedModulePullback B S hS f).obj E)
    exact isPseudoCoherentFrom_of_iso B S hS h₁
      ((((smallEtaleDerivedPullbackData B S hS).compIso (chartMap B S hS Y b)
        (chartToSpace B S hS Y W)).app _).symm ≪≫ e)

/-! ### Descent -/

/-- Let `{W_i ⟶ V}` be an fpqc covering of schemes and `G` in `D_QCoh` of the algebraic space `V`.
If the derived pullbacks of `G` to all `W_i` are `m`-pseudo-coherent, then so is `G`. -/
theorem isPseudoCoherentFrom_of_fpqcPrecoverage_representedSpaceMap {I : Type v}
    {V : BigFppfOver B S hS} {W : I → BigFppfOver B S hS} (r : ∀ i, W i ⟶ V)
    (hr : Presieve.ofArrows (fun i => (BigFppfOver.toScheme B S hS).obj (W i))
      (fun i => (BigFppfOver.toScheme B S hS).map (r i)) ∈
        Scheme.fpqcPrecoverage ((BigFppfOver.toScheme B S hS).obj V))
    (G : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj V) (isAlgebraicSpace_yoneda B S hS V)))
    (hG : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj V)
          (isAlgebraicSpace_yoneda B S hS V)).O))) G) (m : ℤ)
    (h : ∀ i,
      haveI := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
        (representedSpaceMap B S hS (r i))
      (smallEtaleRingedSite B S hS (yoneda.obj (W i))
        (isAlgebraicSpace_yoneda B S hS (W i))).IsPseudoCoherentFrom
          ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS (r i))).obj G) m) :
    (smallEtaleRingedSite B S hS (yoneda.obj V)
      (isAlgebraicSpace_yoneda B S hS V)).IsPseudoCoherentFrom G m := by
  obtain ⟨K, hK, hKf, hKq, ⟨eG⟩⟩ :=
    exists_kFlatComplex_representedAssociatedModule_iso B S hS V G hG
  have hi : ∀ i, AlgebraicGeometry.RingedSpace.IsPseudoCoherentComplexFrom
      (X := ((BigFppfOver.toScheme B S hS).obj (W i)).toRingedSpace)
      (((RingedSpaceModuleAdjunction.modulePullback
        ((BigFppfOver.toScheme B S hS).map (r i)).toLRSHom.toShHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) m := by
    intro i
    have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
      (representedSpaceMap B S hS (r i))
    obtain ⟨e⟩ := nonempty_smallEtaleDerivedModulePullback_representedAssociatedModule_iso B S hS
      (r i) K hK hKf
    exact (isPseudoCoherentFrom_representedAssociatedModule_iff B S hS (W i) _ m).1
      (isPseudoCoherentFrom_of_iso B S hS
        (X := ⟨yoneda.obj (W i), isAlgebraicSpace_yoneda B S hS (W i)⟩) (h i)
        ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS (r i))).mapIso
          eG.symm ≪≫ e))
  have h₃ := DCAG.Cohomology.PseudoCoherence.FpqcDescent.isPseudoCoherentComplexFrom_of_fpqc_kFlat
    _ _ hr K hK hKq m hi
  exact isPseudoCoherentFrom_of_iso B S hS (X := ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)
    ((isPseudoCoherentFrom_representedAssociatedModule_iff B S hS V K m).2 h₃) eG

/-- Let `{Z i ⟶ X}` be an fpqc covering of an algebraic space by schemes and `φ : T ⟶ X` a morphism
from a scheme. The fibre products `Z i ×_X T` are schemes `W i`, and `{W i ⟶ T}` is an fpqc covering
of schemes. -/
private theorem exists_fpqcCovering_of_isFpqcCovering_representable {I : Type v}
    {X : AlgebraicSpaces B S hS} {Z : I → BigFppfOver B S hS}
    (g : ∀ i, (⟨yoneda.obj (Z i), isAlgebraicSpace_yoneda B S hS (Z i)⟩ : AlgebraicSpaces B S hS) ⟶
      X)
    (hg : IsFpqcCovering B S hS fun i => (g i).hom) {T : BigFppfOver B S hS}
    (φ : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶ X) :
    ∃ (W : I → BigFppfOver B S hS) (r : ∀ i, W i ⟶ T)
      (s : ∀ i, (⟨yoneda.obj (W i), isAlgebraicSpace_yoneda B S hS (W i)⟩ :
        AlgebraicSpaces B S hS) ⟶ ⟨yoneda.obj (Z i), isAlgebraicSpace_yoneda B S hS (Z i)⟩),
      (∀ i, representedSpaceMap B S hS (r i) ≫ φ = s i ≫ g i) ∧
        Presieve.ofArrows (fun i => (BigFppfOver.toScheme B S hS).obj (W i))
          (fun i => (BigFppfOver.toScheme B S hS).map (r i)) ∈
            Scheme.fpqcPrecoverage ((BigFppfOver.toScheme B S hS).obj T) := by
  have hrep (i) : yoneda.relativelyRepresentable (g i).hom :=
    (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := X.obj)).mp
      X.property.diagonal_representable (g i).hom
  refine ⟨fun i => (hrep i).pullback φ.hom, fun i => (hrep i).snd φ.hom,
    fun i => ObjectProperty.homMk ((hrep i).fst φ.hom),
    fun i => ObjectProperty.hom_ext _ ((hrep i).isPullback φ.hom).w.symm, ?_⟩
  have h := isFpqcCovering_iso_comp B S hS
    (fun i => ((hrep i).isPullback φ.hom).isoPullback.hom)
    (fun i => pullback.snd (g i).hom φ.hom) (isFpqcCovering_pullback B S hS g φ hg)
  have he : (fun i => ((hrep i).isPullback φ.hom).isoPullback.hom ≫
      pullback.snd (g i).hom φ.hom) = fun i => yoneda.map ((hrep i).snd φ.hom) :=
    funext fun i => IsPullback.isoPullback_hom_snd _
  rw [he] at h
  exact isFpqcCovering_yoneda_of_isCovering B S hS _ _ _
    ⟨isAlgebraicSpace_yoneda B S hS _, fun i => isAlgebraicSpace_yoneda B S hS _, h⟩

/-- Let `{Z_i ⟶ X}` be an fpqc covering of an algebraic space by schemes and `E` in `D_QCoh(𝒪_X)`.
If the derived pullbacks of `E` to all `Z_i` are `m`-pseudo-coherent, then so is `E`. -/
theorem isPseudoCoherentFrom_of_isFpqcCovering_representable {I : Type v}
    {X : AlgebraicSpaces B S hS} {Z : I → BigFppfOver B S hS}
    (g : ∀ i, (⟨yoneda.obj (Z i), isAlgebraicSpace_yoneda B S hS (Z i)⟩ : AlgebraicSpaces B S hS) ⟶
      X)
    (hg : IsFpqcCovering B S hS fun i => (g i).hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) E)
    (m : ℤ)
    (h : ∀ i,
      haveI := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS (g i)
      (smallEtaleRingedSite B S hS (yoneda.obj (Z i))
        (isAlgebraicSpace_yoneda B S hS (Z i))).IsPseudoCoherentFrom
          ((smallEtaleDerivedModulePullback B S hS (g i)).obj E) m) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m := by
  refine isPseudoCoherentFrom_of_charts B S hS E m fun U => ⟨⊤, ?_, fun V _ _ => ?_⟩
  · rw [Sieve.generate_top]
    exact (smallEtaleRingedSite B S hS X.1 X.2).J.top_mem U
  let φ := chartToSpace B S hS X V
  obtain ⟨W, r, s, hsq, hcov⟩ := exists_fpqcCovering_of_isFpqcCovering_representable B S hS g hg φ
  refine isPseudoCoherentFrom_of_fpqcPrecoverage_representedSpaceMap B S hS r hcov _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS φ E hE) m fun i => ?_
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (representedSpaceMap B S hS (r i))
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS (g i)
  exact isPseudoCoherentFrom_derivedPullback_of_comp_eq B S hS (hsq i) E
    (isPseudoCoherentFrom_smallEtaleDerivedModulePullback B S hS (s i) _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (g i) E hE) m (h i))

/-! ### The theorem -/

/-- Let `{X_i ⟶ X}` be an fpqc covering of algebraic spaces and `E` in `D_QCoh(𝒪_X)`. Then `E` is
`m`-pseudo-coherent if and only if its derived pullbacks to all `X_i` are. -/
@[stacks 0DL1 "the full statement, for an arbitrary fpqc covering of algebraic spaces"]
theorem isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering {I : Type v}
    {X : AlgebraicSpaces B S hS} {Xi : I → AlgebraicSpaces B S hS}
    (f : ∀ i, Xi i ⟶ X) (hf : IsFpqcCovering B S hS fun i => (f i).hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) n).obj E).IsQuasicoherentOnSite)
    (m : ℤ) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m ↔
      ∀ i, (smallEtaleRingedSite B S hS (Xi i).1 (Xi i).2).IsPseudoCoherentFrom
        ((smallEtaleDerivedModulePullback B S hS (f i)).obj E) m := by
  refine ⟨fun h i => isPseudoCoherentFrom_smallEtaleDerivedModulePullback B S hS (f i) E hE m h,
    fun h => ?_⟩
  obtain ⟨Z, e, -, hcov⟩ := exists_fpqc_scheme_refinement B S hS X.2 (fun i => (Xi i).2)
    (fun i => (f i).hom) hf
  let ι : ∀ i, (⟨yoneda.obj (Z i), isAlgebraicSpace_yoneda B S hS (Z i)⟩ :
      AlgebraicSpaces B S hS) ⟶ Xi i := fun i => ObjectProperty.homMk (e i)
  refine isPseudoCoherentFrom_of_isFpqcCovering_representable B S hS (fun i => ι i ≫ f i) hcov E hE
    m fun i => ?_
  exact isPseudoCoherentFrom_of_iso B S hS
    (isPseudoCoherentFrom_smallEtaleDerivedModulePullback B S hS (ι i) _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (f i) E hE) m (h i))
    (((smallEtaleDerivedPullbackData B S hS).compIso (ι i) (f i)).app E).symm

end StandardModel

end AlgebraicGeometry.Space
