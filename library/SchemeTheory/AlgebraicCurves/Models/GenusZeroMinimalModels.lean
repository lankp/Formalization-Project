/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/GenusZeroMinimalModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Flat.TorsionFree
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.NormalSheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Divisors.PicardUFD.ProjectiveSpace
public import SchemeTheory.Divisors.ExceptionalCartier
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Set.Function
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.Varieties.ProjectiveCurve.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibreDimension
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.GDelta.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology
public import SchemeTheory.MoreOnMorphisms.FibrewiseDenseRelativeDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MoreOnMorphisms.DenseFlatLocus
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.GenericFlatness
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
public import SchemeTheory.Varieties.ProjectiveSpace.SmoothProjectiveVariety
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularSchemes
public import SchemeTheory.Descent.SchemeProperty.Regular
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.MoreOnAlgebra.DiscreteValuationRing.RamificationIndex
public import Preliminaries.MoreOnAlgebra.Topological
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjPointOfRingHom
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.ComparisonNatural
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import SchemeTheory.Divisors.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.ToProjectiveLine

/-!
# Minimal models of a curve of genus zero are not unique

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `π`. The projective
line `ℙ¹_R` is a minimal model of `ℙ¹_K` for every identification of its generic fibre with
`ℙ¹_K`. Twisting the canonical identification by the automorphism `[u : v] ↦ [π u : v]` of
`ℙ¹_K` gives a second minimal model, and the two are not isomorphic as models.

## Main definitions

* `DCAG.Models.GenusZero.section`: the point `[b : 1]` of `ℙ¹_B` over `Spec B`.

## Main results

* `DCAG.Models.GenusZero.section_comp_scaling`: the scaling sends `[c : 1]` to `[a c : 1]`.
* `DCAG.Models.GenusZero.not_exists_isIso_isModelHom_scaling`: the two models of `ℙ¹_K` given
  by `ℙ¹_R` with the canonical identification and with the identification twisted by the scaling
  by `π` are not isomorphic.

## Implementation notes

A morphism of models `φ : ℙ¹_R ⟶ ℙ¹_R` from the first model to the second restricts on generic
fibres to the scaling by `π`. It sends the `R`-point `[1 : 1]` to the `R`-point `[π : 1]` and
fixes `[0 : 1]`, since `R`-points are determined by their restrictions to `Spec K`, `Spec R` being
reduced and `ℙ¹_R` separated. Over the residue field `[π : 1]` and `[0 : 1]` meet, while `[1 : 1]`
and `[0 : 1]` do not; so `φ` is not a monomorphism, and in particular not an isomorphism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

universe u

namespace DCAG.Models.GenusZero

attribute [local instance] MvPolynomial.gradedAlgebra

section Points

variable (B : Type u) [CommRing B]

/-- The variables are homogeneous of degree one. -/
theorem X_mem (S : Type u) [CommRing S] (i : Fin 2) :
    (X i : MvPolynomial (Fin (1 + 1)) S) ∈
      DCAG.AlgebraicGeometry.ProjPolyChart.polyGrading S 1 1 :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X _ _)

/-- The point of the integral model `Proj ℤ[T₀, T₁]` of `ℙ¹` determined by `φ`, read on the chart
`D₊(Tₛ)`, as a morphism to `projectiveSpaceAtUniverse 1`. -/
def intPointOf {C : Type u} [CommRing C] (φ : MvPolynomial (Fin (1 + 1)) (ULift.{u} ℤ) →+* C)
    (s : Fin 2) (hu : IsUnit (φ (X s))) : Spec (.of C) ⟶ projectiveSpaceAtUniverse.{u} 1 :=
  ProjPoint.point (DCAG.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) 1) φ (X s)
    (X_mem _ s) one_pos hu

end Points

section MapHom

open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

variable {A A' σ τ : Type u} [CommRing A] [CommRing A'] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ A'] [AddSubgroupClass τ A'] (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
  {B : Type u} [CommRing B]

/-- **Points and the morphism of Tag 01MY.** For a graded ring homomorphism `ψ : 𝒜 → ℬ` defined
everywhere on `Proj ℬ`, the point of `Proj ℬ` determined by `φ`, followed by the induced morphism
`Proj ℬ ⟶ Proj 𝒜`, is the point determined by `φ ∘ ψ`. -/
theorem point_comp_mapHom (ψ : 𝒜 →+*ᵍ ℬ) (hdom : mapDomain 𝒜 ℬ ψ = ⊤) (φ : A' →+* B)
    {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d) (hu : IsUnit (φ (ψ s))) :
    ProjPoint.point ℬ φ (ψ s) (ψ.2 hs) hd hu ≫ (Scheme.topIso _).inv ≫
        (Scheme.isoOfEq _ hdom.symm).hom ≫ mapHom 𝒜 ℬ ψ =
      ProjPoint.point 𝒜 (φ.comp (ψ : A →+* A')) s hs hd hu := by
  have hι : (Proj.basicOpen ℬ (ψ s)).ι ≫ (Scheme.topIso _).inv ≫
      (Scheme.isoOfEq _ hdom.symm).hom =
        (AlgebraicGeometry.Proj ℬ).homOfLE (basicOpen_le_mapDomain 𝒜 ℬ ψ hd hs) := by
    rw [← cancel_mono (Scheme.Opens.ι _)]
    simp
  unfold ProjPoint.point
  rw [Proj.awayι, Category.assoc, Category.assoc, reassoc_of% hι, homOfLE_mapHom, mapAwayHom,
    ← Proj.basicOpenIsoSpec_hom ℬ (ψ s) (ψ.2 hs) hd, Iso.inv_hom_id_assoc, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ProjPoint.awayEval_comp_awayMapOfGraded 𝒜 ψ φ hs hu]

end MapHom

section Comparison

open DCAG.AlgebraicGeometry.ProjBaseChange DCAG.AlgebraicGeometry.ProjPolyChart

variable (B : Type u) [CommRing B]

/-- The comparison of the two models, followed by the projection to `Spec B`. -/
private theorem polynomialComparison_inv_fst :
    (polynomialComparison B 1).iso.inv ≫ pullback.fst _ _ =
      Proj.toSpecZero (polyGrading B 1) ≫
        Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' (polyGrading B 1)).comp
          (algebraMap B (MvPolynomial (Fin (1 + 1)) B)))) := by
  rw [← (polynomialComparison B 1).toBase, Iso.inv_hom_id_assoc]

/-- The comparison of the two models, followed by the projection to `ℙ¹_ℤ`. -/
private theorem polynomialComparison_inv_snd :
    (polynomialComparison B 1).iso.inv ≫ pullback.snd _ _ =
      coordinateProjMap B 1 (polynomialComparison B 1).coordinateMap
        (polynomialComparison B 1).domain_eq_top := by
  rw [Iso.inv_comp_eq]
  exact (polynomialComparison B 1).toIntegral.symm

/-- The comparison of the two models sends the coordinate `Tₛ` to itself. -/
private theorem coordinateMap_X_eq (s : Fin 2) :
    (polynomialComparison B 1).coordinateMap (X s) = (X s : MvPolynomial (Fin (1 + 1)) B) := by
  rw [(polynomialComparison B 1).coordinateMap_apply]
  exact map_X _ _

/-- The degree-zero projection fixes the constants. -/
private theorem projZeroRingHom'_C (a : B) :
    (↑(GradedRing.projZeroRingHom' (polyGrading B 1) (C a)) : MvPolynomial (Fin (1 + 1)) B) =
      C a := by
  rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply,
    DirectSum.decompose_of_mem_same (polyGrading B 1)
      ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ _))]

/-- The comparison of the two models sends the coordinate `Tₛ` to itself. -/
theorem coordinateMap_X (s : Fin 2) :
    (polynomialComparison B 1).coordinateMap (X s) = (X s : MvPolynomial (Fin (1 + 1)) B) :=
  coordinateMap_X_eq B s

/-- **Points of the polynomial model of `ℙ¹_B`, read on the base-change model.** The point of
`Proj B[T₀, T₁]` determined by `φ : B[T₀, T₁] →+* C` corresponds, under the comparison of the two
models, to the point of `ℙ¹_B` lying over `Spec(φ|_B)` and determined by `φ` on `ℤ[T₀, T₁]`. -/
theorem point_comp_iso_inv {L : Type u} [CommRing L] (φ : MvPolynomial (Fin (1 + 1)) B →+* L)
    (s : Fin 2) (hu : IsUnit (φ (X s))) :
    ProjPoint.point (polyGrading B 1) φ (X s) (X_mem _ s) one_pos hu ≫
        (polynomialComparison B 1).iso.inv =
      pullback.lift (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap B _))))
        (intPointOf (φ.comp ((polynomialComparison B 1).coordinateMap :
            MvPolynomial (Fin (1 + 1)) (ULift.{u} ℤ) →+* MvPolynomial (Fin (1 + 1)) B))
          s (by
            change IsUnit (φ ((polynomialComparison B 1).coordinateMap (X s)))
            rw [coordinateMap_X]; exact hu))
        (terminal.hom_ext _ _) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, polynomialComparison_inv_fst, pullback.lift_fst, ← Category.assoc,
      ProjPoint.point_comp_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have key : (φ.comp (algebraMap (polyGrading B 1 0) (MvPolynomial (Fin (1 + 1)) B))).comp
        ((GradedRing.projZeroRingHom' (polyGrading B 1)).comp
          (algebraMap B (MvPolynomial (Fin (1 + 1)) B))) =
        φ.comp (algebraMap B (MvPolynomial (Fin (1 + 1)) B)) := by
      ext a
      change φ (↑(GradedRing.projZeroRingHom' (polyGrading B 1) (C a))) = φ (C a)
      rw [projZeroRingHom'_C]
    rw [key]
  · rw [Category.assoc, polynomialComparison_inv_snd, pullback.lift_snd,
      ProjPoint.point_congr _ _ (coordinateMap_X B s).symm
      _ ((polynomialComparison B 1).coordinateMap.2 (X_mem _ s)) _ _
      (by rwa [coordinateMap_X])]
    exact point_comp_mapHom _ _ (polynomialComparison B 1).coordinateMap
      (polynomialComparison B 1).domain_eq_top φ (X_mem _ s) one_pos _

end Comparison

end DCAG.Models.GenusZero

end
