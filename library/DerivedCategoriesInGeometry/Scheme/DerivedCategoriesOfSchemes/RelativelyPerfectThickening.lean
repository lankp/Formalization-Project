/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectThickening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Preliminaries.CohomologyOfSheaves.TransportAlongIso
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentLocal
public import Preliminaries.CohomologyOfSheaves.RestrictPseudoCoherentPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardRelative
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentStandardModel
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.Lifting
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Algebra.Polynomial.Div
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import SchemeTheory.Descent.FpqcQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import SchemeTheory.Schemes.Modules.TildeExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectImage
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate

/-!
# Relative perfectness across a finite-order thickening of the base

Consider a cartesian diagram of schemes with `i : X ⟶ X'`, `f : X ⟶ Y`, `f' : X' ⟶ Y'` and
`j : Y ⟶ Y'`, in which `f'` is flat and locally of finite presentation and `j` is a finite-order
thickening. Stacks 0DJY asserts that an object `E'` of `D(𝒪_{X'})` whose derived pullback
`E = Li^*E'` is `Y`-perfect is itself `Y'`-perfect.

Relative perfectness (Stacks 0DI0) is the conjunction of pseudo-coherence and locally finite Tor
dimension over `f^{-1}𝒪_Y`. The first conjunct is Stacks 0DJX, which needs nothing of the square
beyond that `i` is a finite-order thickening — and it is, by Stacks 09ZU. This file carries the
*local* content of the second conjunct: the transfer of a Tor-amplitude bound, at one point of
`X`, from the local ring of `Y` to the local ring of `Y'`.

## Main results

* `DCAG.Thickenings.hasTorAmplitude_restrictModules_iff_forall_stalk`: Stacks 09U9 on an open
  subspace of a *bare* ringed space, with the stalks read on the ambient space. This is the rung
  that lets the open covering in part (3) of Stacks 08CG be entered at all.

## How the local statement is assembled

At a point `x` of `X` the four local rings `𝒪_{Y', j (f x)}`, `𝒪_{Y, f x}`, `𝒪_{X', i x}`,
`𝒪_{X, x}` form a pushout square. That is
`DCAG.Cohomology.StalkPushout.isPushout_stalk_of_isPullback`, and it uses that `j` is a closed
immersion: the kernel of `𝒪_{X', i x} ⟶ 𝒪_{X, x}` is generated by the image of the kernel of
`𝒪_{Y', j (f x)} ⟶ 𝒪_{Y, f x}`. Flatness of `f'` makes `𝒪_{X', i x}` a flat algebra over
`𝒪_{Y', j (f x)}`, so the two are Tor independent over it and the base-change comparison of
Stacks 065Z is invertible (Stacks 0661). The thickening makes
`𝒪_{Y', j (f x)} ⟶ 𝒪_{Y, f x}` surjective with nilpotent kernel, so the nilpotent dévissage of
Stacks 0H75 reflects the Tor-amplitude bound along it. Finally the stalk of a derived pullback is
the derived extension of scalars along the stalk map, by
`AlgebraicGeometry.derivedPullbackStalkIso`, which is what identifies the object the bound is
transferred to.

## Implementation notes

**The tag is carried only on the pseudo-coherence conjunct, and the attribute says so.** The
Tor-dimension conjunct of `AlgebraicGeometry.Scheme.Hom.IsPerfectRelativeTo` is
`AlgebraicGeometry.RingedSpace.LocallyHasFiniteTorDimension` on the inverse-image ringed space
`(X, f^{-1}𝒪_Y)`, read at a
`AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring`; the result proved here is
stalkwise. Reaching one from the other needs a comparison that this development does not have,
and the gap is sharp enough to name.

Unfolded, that conjunct is an open covering `{U i}` of `X` on each member of which
`HasTorAmplitude ((X, f^{-1}𝒪_Y)|_{U i})` holds for the restriction of the object. Every
mathematical input is now available:
`AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_iff_of_tensor_eq` pins the
certificate family to the canonical one;
`DCAG.Cohomology.TorAmplitude.hasTorAmplitude_of_iSup_eq_top` and
`hasTorAmplitude_restrictModules` pass between the local and the global condition at a fixed
interval;
`DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeCanonical_forall_stalk_iff` is
Stacks 09U9 for an arbitrary ringed space;
`AlgebraicGeometry.RingedSpace.restrictModulesStalkNatIso` of
`Preliminaries.SheavesOfModules.StalkRestrictOpen` compares module stalks across
restriction to an open subspace of a *bare* ringed space, which is what `(X, f^{-1}𝒪_Y)` is;
`AlgebraicGeometry.SheafOfModules.stalkFunctorRestrictScalarsFunctorIso` is the stalk of a
restriction of scalars; and `DCAG.SheafifyStalk.stalkMap_hom_eq_comp` identifies the stalk of
the structural map of `f` with the stalk map of `f` after
`DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso`. It is also worth recording that
`AlgebraicGeometry.derivedStalkFunctor` is by definition
`AlgebraicGeometry.SheafOfModules.stalkFunctor` followed by
`CategoryTheory.Functor.mapDerivedCategory`, so the vocabulary of the point-level result above
and the vocabulary of Stacks 09U9 are the same; no crossing is needed there.

The covering can now be entered:
`DCAG.Thickenings.hasTorAmplitude_restrictModules_iff_forall_stalk` above is
Stacks 09U9 on an open subspace of a bare ringed space with the stalks read on the
ambient space, which is precisely the step that part (3) of Stacks 08CG needs and that was
missing. It is built from
`DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeCanonical_forall_stalk_iff`,
`AlgebraicGeometry.RingedSpace.restrictModulesStalkNatIso` and
`CategoryTheory.Functor.mapDerivedCategoryCompIso`, with the exactness and `CommRing` instances
of `Preliminaries.SheavesOfModules.StalkRestrictOpenExactness`.

What is still owed is the companion step for the *coefficients*: the stalk of
`AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction` at `y`, read over the stalk of
`f^{-1}𝒪_Y`, against the stalk of the object read over `𝒪_{Y, f y}` along the stalk map of `f`.
Its two ingredients are in place —
`AlgebraicGeometry.SheafOfModules.stalkFunctorRestrictScalarsFunctorIso` for the stalk of a
restriction of scalars, and
`DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso_hom_comp_stalkMap` for the factorisation
of the resulting coefficient map through the comparison `(f^{-1}𝒪_Y)_y ≅ 𝒪_{Y, f y}` — and the
derived transport is again `CategoryTheory.Functor.mapDerivedCategoryCompIso`. The obstacle is a
third spelling of the sheaf of rings of a scheme: the target of
`AlgebraicGeometry.Scheme.Hom.inverseImageRingToStructure`, hence the right-hand side of that
first isomorphism, is `StrictlyPerfect.structureSheafOfRings X.toRingedSpace`, whereas
`AlgebraicGeometry.Scheme.Hom.stalkMap` and `AlgebraicGeometry.derivedStalkFunctor` are read at
`X.ringCatSheaf`. The two are equal by `rfl` at default transparency but not reducibly, so
`ModuleCat ↑(TopCat.Presheaf.stalk (structureSheafOfRings X.toRingedSpace).obj y)` and
`ModuleCat ↑(X.presheaf.stalk y)` are rejected as the same type where instances are involved.
What closes it is the analogue, for `X.ringCatSheaf`, of the bridges
`AlgebraicGeometry.RingedSpace.structureSheafOfRings_eq_tensorRingSheaf` and
`stalkFunctor_eq_tensorRingSheaf` already recorded for the
`DCAG.SheafOfModules.Tensor.ringSheaf` spelling. See also the implementation notes of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectDerivedSections`,
which record that the
Tor-dimension clause of Stacks 0DI2 has no affine-locality assembly.

The point of the conclusion is written `j (f x)` and not `f' (i x)`: those are equal only
propositionally, and the structure map `𝒪_{Y', j (f x)} ⟶ 𝒪_{X', i x}` is accordingly the stalk
map of `f'` precomposed with `TopCat.Presheaf.stalkCongr`. That is the spelling the pushout
square of local rings is stated at, and the spelling at which the two scalar towers it needs can
be produced.

`DCAG.Thickenings.surjective_and_isNilpotent_ker_stalkMap` supersedes the `private`
`AlgebraicGeometry.stalkMap_ker_isNilpotent_of_finiteOrder` of
`StacksFrontier.AlgebraicGeometry.Thickenings.Flatness`, which proves the same nilpotence by the
same route but cannot be used outside that file; the surjectivity clause is new. That private
copy is a dedup target: it should be deleted in favour of this one.

Both ring-level statements are in one universe. That is the generality of Stacks 065Z, whose
base-change square involves four rings and is stated with a single module universe common to all
of them, and it is the universe pattern the stalks of a `Scheme.{u}` inhabit.

## References

* [Stacks Project, Tag 0DJY](https://stacks.math.columbia.edu/tag/0DJY)
* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 0DJX](https://stacks.math.columbia.edu/tag/0DJX)
* [Stacks Project, Tag 0DJG](https://stacks.math.columbia.edu/tag/0DJG)
* [Stacks Project, Tag 09ZU](https://stacks.math.columbia.edu/tag/09ZU)
* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0H75](https://stacks.math.columbia.edu/tag/0H75)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open StrictlyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace DCAG.Thickenings

/-! ### Entering the covering of the Tor-dimension clause -/

/-- Canonical Tor amplitude depends only on the isomorphism class of an object of `D(R)`. -/
private lemma hasTorAmplitudeCanonical_iff_of_iso {R : Type u} [CommRing R]
    {E F : DerivedCategory (ModuleCat.{u} R)} (e : E ≅ F) (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R E a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonical R F a b :=
  ⟨AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b,
    AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b⟩

open DCAG.TorAmplitude AlgebraicGeometry.AffineRelativeTorAmplitude in
/-- Canonical Tor amplitude is unchanged by restricting scalars along a ring isomorphism, for an
arbitrary object of the derived category. This is
`hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff` of
`AlgebraicGeometry.AffineRelativeTorAmplitude`, stated there for an object in the image of
`DerivedCategory.Q`, transported along the canonical representative
`DerivedCategory.Q.objPreimage`. -/
theorem hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff'
    {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (E : DerivedCategory (ModuleCat.{u} S)) (a b : ℤ) :
    HasTorAmplitudeCanonical R
        ((ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.obj E) a b ↔
      HasTorAmplitudeCanonical S E a b := by
  set K := DerivedCategory.Q.objPreimage E
  have eK : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have ei : (ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.obj E ≅
      DerivedCategory.Q.obj (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) :=
    (ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.mapIso eK.symm ≪≫
      (ModuleCat.restrictScalars e.toRingHom).mapDerivedCategoryFactors.app K
  rw [← hasTorAmplitudeCanonical_iff_of_iso eK a b]
  exact (hasTorAmplitudeCanonical_iff_of_iso ei a b).trans
    (hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff e K a b)

open DCAG.TorAmplitude in
/-- **Stacks 09U9 on an open subspace of a bare ringed space, with the stalks read upstairs.**
The restriction of an object of `D(𝒪_W)` to an open `U` has Tor amplitude in `[a, b]` on `W|_U`
exactly when at every point of `U` its stalk has canonical Tor amplitude in `[a, b]` over the
stalk ring of `W`.

Stacks 09U9 for the ringed space `W|_U` is
`DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeCanonical_forall_stalk_iff`; its
quantifier runs over the points of `U`, and at such a point the stalk of the restriction is the
stalk on `W`, by `AlgebraicGeometry.RingedSpace.restrictModulesStalkNatIso` transported to
derived categories by `CategoryTheory.Functor.mapDerivedCategoryCompIso`. The change of
coefficient ring is along `AlgebraicGeometry.RingedSpace.restrictModulesStalkRingIso`, a ring
isomorphism, so it does not move canonical Tor amplitude. -/
public theorem hasTorAmplitude_restrictModules_iff_forall_stalk (W : RingedSpace.{u, u})
    (U : Opens W.carrier) (G : DerivedCategory (OXMod.{u, u} W)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude (W.restrict U.isOpenEmbedding)
        ((RingedSpace.restrictModules.{u, u} W U).mapDerivedCategory.obj G) a b ↔
      ∀ y : W.carrier, y ∈ U →
        HasTorAmplitudeCanonical
          (TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafOfRings.{u} W).obj y)
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings.{u} W) y
            ).mapDerivedCategory.obj G) a b := by
  have per : ∀ (y : W.carrier) (hy : y ∈ U),
      HasTorAmplitudeCanonical
          (TopCat.Presheaf.stalk (C := RingCat.{u})
            (structureSheafOfRings.{u} (W.restrict U.isOpenEmbedding)).obj ⟨y, hy⟩)
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u} (W.restrict U.isOpenEmbedding)) ⟨y, hy⟩
              ).mapDerivedCategory.obj
            ((RingedSpace.restrictModules.{u, u} W U).mapDerivedCategory.obj G)) a b ↔
        HasTorAmplitudeCanonical
          (TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafOfRings.{u} W).obj y)
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings.{u} W) y
            ).mapDerivedCategory.obj G) a b := by
    intro y hy
    have hbij : Function.Bijective (RingedSpace.restrictModulesStalkRingIso W U hy).hom.hom :=
      (ConcreteCategory.isIso_iff_bijective
        (RingedSpace.restrictModulesStalkRingIso W U hy).hom).mp inferInstance
    have eobj := ((Functor.mapDerivedCategoryCompIsoOfCompIso
        (RingedSpace.restrictModulesStalkNatIso W U hy) ≪≫
      (Functor.mapDerivedCategoryCompIsoOfCompIso (Iso.refl
        (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings.{u} W) y ⋙
          ModuleCat.restrictScalars.{u}
            (RingedSpace.restrictModulesStalkRingIso W U hy).hom.hom))).symm).app G)
    exact (hasTorAmplitudeCanonical_iff_of_iso eobj a b).trans
      (hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff' (RingEquiv.ofBijective _ hbij) _ a b)
  exact (DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeCanonical_forall_stalk_iff
      (W.restrict U.isOpenEmbedding).sheaf _ a b).trans
    ⟨fun h y hy => (per y hy).1 (h ⟨y, hy⟩), fun h z => (per z.1 z.2).2 (h z.1 z.2)⟩

end DCAG.Thickenings

end
