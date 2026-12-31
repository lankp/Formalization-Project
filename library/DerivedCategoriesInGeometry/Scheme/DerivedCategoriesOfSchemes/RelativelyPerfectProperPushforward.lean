/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectProperPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionDirectImage
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift

/-!
# Derived direct images of relatively perfect complexes over a Noetherian base

Let `f : X ⟶ S` be a proper and flat morphism of finite presentation with `S` Noetherian, and let
`E` be an `S`-perfect complex on `X`.  Then `Rf_* E` is perfect.  This is the Noetherian case of
[Stacks, Tag 0DJT].

## Main results

*
  `RelativelyPerfectProperPushforward.isCoherent_homology_and_bounds_of_isPerfectRelativeTo`:
  `E` is bounded with coherent cohomology.
*
  `RelativelyPerfectProperPushforward.isPerfect_derivedPushforward_of_isPerfectRelativeTo`:
  `Rf_* E` is perfect.

## References

* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 0DJT](https://stacks.math.columbia.edu/tag/0DJT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProperSupportCoherent

universe u

namespace DCAG.AlgebraicGeometry.RelativelyPerfectProperPushforward

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}} (f : X ⟶ S)

section Certificates

variable [Flat f] [LocallyOfFinitePresentation f]

/-- A choice, for every open `U` of `X`, of a derived tensor product of modules over the restriction
of `f⁻¹𝒪_S` to `U`. The Tor amplitude over `S` in the definition of an `S`-perfect complex is
measured with it. -/
abbrev TensorFamily : Type _ :=
  ∀ U : Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
    RingedSpace.CertifiedDerivedSheafTensoring
      ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding)

/-- The property of such a choice that it derives the tensor product over `f⁻¹𝒪_S` on every open.
-/
abbrev IsGenuineTensorFamily (D : TensorFamily f) : Prop :=
  ∀ U : Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
    (D U).tensor = DCAG.SheafOfModules.Tensor.sheafTensor
      ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding).sheaf

end Certificates

section ProperSupport

/-- Every closed subset of the source of a proper morphism is proper over the target. -/
theorem isProperOver_of_isProper [IsProper f] (T : Closeds X) : IsProperOver f T := by
  change IsProper ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ f)
  infer_instance

end ProperSupport

section Hypotheses

variable [IsNoetherian S] [IsProper f] [Flat f] [LocallyOfFinitePresentation f]

/-- Let `f : X ⟶ S` be proper, flat and of finite presentation with `S` Noetherian, and let `E` be
an `S`-perfect complex on `X`.  Then `E` is bounded with coherent cohomology. -/
theorem isCoherent_homology_and_bounds_of_isPerfectRelativeTo (D : TensorFamily f)
    (hD : IsGenuineTensorFamily f D) (E : DerivedCategory X.Modules)
    (hE : f.IsPerfectRelativeTo D E) :
    (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent) ∧
      ∃ a b : ℤ, E.IsGE a ∧ E.IsLE b := by
  have hXnoeth : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  have hqc := AlgebraicGeometry.isQuasicoherentDerived_of_isPseudoCoherent X E hE.1
  obtain ⟨⟨b, hb⟩, hcoh⟩ :=
    (AlgebraicGeometry.isPseudoCoherent_iff_boundedAbove_coherent_homology X ⟨E,
      AlgebraicGeometry.isQuasicoherentDerived_of_isPseudoCoherent X E hE.1⟩).1 hE.1
  obtain ⟨a, hGE⟩ := AlgebraicGeometry.exists_isGE_of_isPerfectRelativeTo f D hD E hE
  exact ⟨hcoh, a, b, hGE, (DerivedCategory.isLE_iff E b).2 fun j hj ↦ hb j hj⟩

/-- Let `f : X ⟶ S` be proper, flat and of finite presentation with `S` Noetherian, and let `E` be
an `S`-perfect complex on `X`.  Then `Rf_* E` is pseudo-coherent. -/
theorem isPseudoCoherent_derivedPushforward_of_isPerfectRelativeTo (D : TensorFamily f)
    (hD : IsGenuineTensorFamily f D) (E : DerivedCategory X.Modules)
    (hE : f.IsPerfectRelativeTo D E) :
    AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj E) := by
  obtain ⟨hcoh, a, b, hGE, hLE⟩ :=
    isCoherent_homology_and_bounds_of_isPerfectRelativeTo f D hD E hE
  exact isPseudoCoherent_derivedPushforward_of_isProperOver_supp f E hcoh
    (fun _ ↦ isProperOver_of_isProper f _) a b hGE hLE

/-- Let `f : X ⟶ S` be proper, flat and of finite presentation with `S` Noetherian.  Then `Rf_* K`
has locally finite Tor dimension for every `S`-perfect complex `K`.  See [Stacks, Tag 08EV] and
[SGA, 5 III 6.2]. -/
theorem locallyHasFiniteTorDimension_derivedPushforward_of_isPerfectRelativeTo (D : TensorFamily f)
    (hD : IsGenuineTensorFamily f D) (K : DerivedCategory X.Modules)
    (hK : f.IsPerfectRelativeTo D K) :
    DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension S.toRingedSpace
      ((derivedPushforwardModules f).obj K) := by
  have hXnoeth : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  have hqc := AlgebraicGeometry.isQuasicoherentDerived_of_isPseudoCoherent X K hK.1
  have : CompactSpace (RingedSpace.inverseImage S.toRingedSpace f.base).carrier :=
    inferInstanceAs (CompactSpace X)
  have htor : DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension
      (RingedSpace.inverseImage S.toRingedSpace f.base)
      ((Scheme.Hom.derivedScalarRestriction f).obj K) :=
    (AffineRelativeTorAmplitude.locallyHasFiniteTorDimension_iff_hasFiniteTorDimension
      _).1 ((RingedSpace.locallyHasFiniteTorDimension_iff_of_tensor_eq _ D (fun U ↦ hD U) _).1
        hK.2)
  exact AlgebraicGeometry.locallyHasFiniteTorDimension_derivedPushforward_of_isProperOver f K hqc
    ⊤ (isProperOver_of_isProper f ⊤) (fun _ ↦ by simp)
    ((AlgebraicGeometry.hasFiniteTorDimension_derivedScalarRestriction_iff f K).1 htor)

/-- Let `f : X ⟶ S` be proper, flat and of finite presentation with `S` Noetherian, and let `E` be
an `S`-perfect complex on `X`.  Then `Rf_* E` is perfect ([Stacks, Tag 0DJT], for `S` Noetherian).
-/
@[sga "6 0 3.1" "special case",
  sga "6 0 4.1" "f proper, special case",
  sga "6 III 2.1" "Case Y = S",
  sga "6 III 2.2" "special case",
  sga "6 III 4.8" "clause (a), case Y = S",
  sga "6 IV 3.3.2" "3.3.2.3, special case",
  sga "6 XIV 2.2" "special case"]
theorem isPerfect_derivedPushforward_of_isPerfectRelativeTo (D : TensorFamily f)
    (hD : IsGenuineTensorFamily f D) (E : DerivedCategory X.Modules)
    (hE : f.IsPerfectRelativeTo D E) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj E) :=
  DCAG.Cohomology.TorAmplitude.isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension
    (X := S.toRingedSpace) ((derivedPushforwardModules f).obj E)
    (isPseudoCoherent_derivedPushforward_of_isPerfectRelativeTo f D hD E hE)
    (locallyHasFiniteTorDimension_derivedPushforward_of_isPerfectRelativeTo f D hD E hE)

end Hypotheses

end DCAG.AlgebraicGeometry.RelativelyPerfectProperPushforward

end
