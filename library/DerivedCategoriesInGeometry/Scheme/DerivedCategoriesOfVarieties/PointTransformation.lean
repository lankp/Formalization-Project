/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleVanishingOnClosedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSectionsOfTheRingedSite
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StructureSheafSpelling
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.CohomologyGapSplitting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DiagonalCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PointSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtLocalToGlobal
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.CohomologyOfSheaves.Cech.ComplexComparison
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaTriangles
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.BoundedAmplitude
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteFreeTensor
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.CohomologySplitting
public import Preliminaries.DerivedCategories.DerivedCategory.RightAcyclicComposition
public import Preliminaries.DerivedCategories.Modules.ResidueExtension
public import Preliminaries.DerivedCategories.Shift.ExtendByZero
public import Preliminaries.DerivedCategories.TopDegreeBaseChange.TopSingleProjection
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.SectionRingGeometric.UnitScalar
public import Preliminaries.Topology.Dimension.CoheightClosedSubset
public import SchemeTheory.CohomologyOfSchemes.AffineCover.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.CohomologyOfSchemes.ExtFromStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Descent.LocalProperties.Regular
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.ReflexiveOpenEquivalence.RestrictStalk
public import SchemeTheory.LimitsOfSchemes.ContractingRationalCurves
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.Absolute
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.LimitsOfSchemes.TopDegreePullbackIdentity
public import SchemeTheory.LimitsOfSchemes.TopDegreeTensorNaturality
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeNeighbourhood
public import SchemeTheory.MorphismsOfSchemes.FiniteType.NoetherianSource
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Affine
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import SchemeTheory.PropertiesOfSchemes.LocallySplitShortExact
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic
public import SchemeTheory.PropertiesOfSchemes.NormalCoproduct
public import SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality
public import SchemeTheory.Schemes.Modules.MapsFromSkyscraper
public import SchemeTheory.Varieties.Curve.SmoothStalk

/-!
# The transformation of the identity attached to a closed point of a curve

Let `X` be a regular Noetherian scheme of dimension `1` over a field, whose coherent sheaves have
finite-dimensional endomorphism rings. Every object of `D^b_coh(X)` is a finite direct sum of shifts
of indecomposable coherent sheaves, because it is the direct sum of its truncations
([Stacks, Tag 0FZ4]). A closed point `x` defines a transformation `𝟭 ⟶ [1]` of `D^b_coh(X)` that
commutes with the shifts, is a multiple of the class of the self-extension at the skyscraper sheaf
at `x`, and is zero at the other indecomposable coherent sheaves ([CS12, proof of Proposition 2.3]).

The shift `[1]` carries the structure `CategoryTheory.shiftFunctorSignedCommShift`, with the sign
`(-1)^(m * n)`, for which it is a triangulated functor.

## Main definitions

* `AlgebraicGeometry.indecomposableCoherent`: the indecomposable coherent sheaves, in `D^b_coh(X)`.
* `AlgebraicGeometry.quotientSkyscraper`: the skyscraper sheaf with value `𝒪_{X,x} ⧸ (t ^ n)`.

## Main results

* `AlgebraicGeometry.finiteSums_indecomposableCoherent`: the decomposition.
* `AlgebraicGeometry.exists_natTrans_shift_one_quotientSkyscraper`: the transformation.

## References

* [CS12] A. Canonaco, P. Stellari, *Non-uniqueness of Fourier–Mukai kernels*, Proposition 2.3.
* [Stacks Project, Tag 0FZ3](https://stacks.math.columbia.edu/tag/0FZ3)
* [Stacks Project, Tag 0FZ4](https://stacks.math.columbia.edu/tag/0FZ4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite DerivedCategoryB
open AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard shiftFunctorSignedCommShift

section Coherent

variable {X : Scheme.{u}}

/-- The class of coherent modules on a scheme.  It is AxiomMath's
`DCAG.SheafOfModules.coherentModules`, written for the category `X.Modules`, in which the
instances of that class are not found.  An abbreviation, so that it unfolds to
`fun M ↦ M.IsCoherent`, the class in AxiomMath's `boundedCoherentDerived` and
`isWeakSerreClass_coherentModules`. -/
abbrev coherentModules (X : Scheme.{u}) : ObjectProperty X.Modules := fun M ↦ M.IsCoherent

instance : (coherentModules X).IsWeakSerreClass := isWeakSerreClass_coherentModules X

instance : (coherentModules X).IsStableUnderRetracts where
  of_retract h hY := retract_mem_of_isWeakSerre _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass (coherentModules X)) h hY

/-- The objects of `D^b_coh(X)` isomorphic to an indecomposable coherent module in degree `0`. -/
def indecomposableCoherent (X : Scheme.{u}) : ObjectProperty (BoundedCoherentDerived X) :=
  (singleOf fun M : X.Modules ↦ M.IsCoherent ∧ Indecomposable M).inverseImage
    (boundedCoherentDerived X).ι

/-- An object `K` of `D^b_coh(X)` belongs to `indecomposableCoherent X` if and only if it is
isomorphic to `F[0]` for an indecomposable coherent module `F`. -/
lemma indecomposableCoherent_iff {K : BoundedCoherentDerived X} :
    indecomposableCoherent X K ↔ ∃ F : X.Modules, (F.IsCoherent ∧ Indecomposable F) ∧
      Nonempty ((DerivedCategory.singleFunctor X.Modules 0).obj F ≅ K.obj) :=
  singleOf_iff

variable [IsNoetherian X] (hX : IsRegular X) (hd : topologicalKrullDim X = 1)

instance : (boundedCoherentDerived X).IsClosedUnderIsomorphisms :=
  derivedCategoryBBounded_isClosedUnderIsomorphisms _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass (coherentModules X))

omit [IsNoetherian X] in
/-- A coherent sheaf placed in degree `0` is an object of `D^b_coh(X)`. -/
theorem boundedCoherentDerived_single {F : X.Modules} (hF : F.IsCoherent) :
    boundedCoherentDerived X ((DerivedCategory.singleFunctor X.Modules 0).obj F) :=
  have h := derivedCategoryBPlus_singleFunctor_obj (coherentModules X)
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _) F hF
  ⟨⟨h.1, 0, fun n hn ↦ isZero_of_isLE _ 0 n hn⟩, h.2⟩

omit [IsNoetherian X] in
/-- An object of `D^b_coh(X)` is bounded. -/
theorem bounded_of_boundedCoherentDerived {K : DerivedCategory X.Modules}
    (hK : boundedCoherentDerived X K) : DerivedCategory.TStructure.t.bounded K := by
  rw [boundedCoherentDerived, derivedCategoryBBounded_eq_bounded_inf] at hK
  exact hK.1

include hX hd in
/-- On a regular scheme of dimension `1` there are no nonzero morphisms from a complex in degrees
`≥ a + 1` to a complex in degrees `≤ a - 1`, for bounded complexes with coherent cohomology. -/
theorem subsingleton_hom_of_isGE_of_isLE (K L : DerivedCategory X.Modules) (a : ℤ)
    (hK : boundedCoherentDerived X K) (hL : boundedCoherentDerived X L) (hKa : K.IsGE (a + 1))
    (hLa : L.IsLE (a - 1)) : Subsingleton (K ⟶ L) :=
  subsingleton_hom_of_homology_separated_of_isRegular X hX 1 (by simpa using hd) K L a
    (bounded_of_boundedCoherentDerived hK) (bounded_of_boundedCoherentDerived hL) hK.2 hL.2
    (fun i hi ↦ K.isZero_of_isGE (a + 1) i (by simpa using hi))
    fun i hi ↦ L.isZero_of_isLE (a - 1) i (by lia)

include hX hd in
/-- On a regular scheme of dimension `1` an object of `D^b_coh(X)` is the direct sum of its
truncations in degrees `≤ a` and `≥ a + 1` ([Stacks, Tag 0FZ4],
`AlgebraicGeometry.exists_iso_biprod_truncations`, whose condition on the cohomology is empty in
dimension `1`). -/
theorem nonempty_iso_biprod_truncations (K : DerivedCategory X.Modules) (a : ℤ)
    (hK : boundedCoherentDerived X K) :
    Nonempty (K ≅ (DerivedCategory.TStructure.t.truncLE a).obj K ⊞
      (DerivedCategory.TStructure.t.truncGE (a + 1)).obj K) := by
  have h := exists_iso_biprod_truncations X hX 1 (by simpa using hd) one_pos K
    (bounded_of_boundedCoherentDerived hK) hK.2 a fun i _ _ ↦ by lia
  rwa [Nat.cast_one] at h

include hX hd in
/-- **Every object of `D^b_coh(X)` is a finite direct sum of shifts of indecomposable coherent
sheaves**, for a regular scheme `X` of dimension `1` over a field whose coherent sheaves have
finite-dimensional endomorphism rings ([Stacks, Tag 0FZ4]). -/
theorem finiteSums_indecomposableCoherent (k : Type*) [Field k] [Linear k X.Modules]
    (hk : ∀ F : X.Modules, F.IsCoherent → FiniteDimensional k (F ⟶ F))
    (K : BoundedCoherentDerived X) :
    ((indecomposableCoherent X).shiftClosure ℤ).finiteSums K := by
  let I : ObjectProperty X.Modules := fun M ↦ M.IsCoherent ∧ Indecomposable M
  let S := DerivedCategory.singleFunctor X.Modules 0
  have hI : (singleOf I).shiftClosure ℤ ≤ boundedCoherentDerived X := by
    rintro Y ⟨Y', n, e, hY'⟩
    obtain ⟨F, hF, ⟨i⟩⟩ := singleOf_iff.1 hY'
    exact (boundedCoherentDerived X).prop_of_iso ((shiftFunctor _ n).mapIso i ≪≫ e.symm)
      ((boundedCoherentDerived X).le_shift n _ (boundedCoherentDerived_single hF.1))
  have h₁ := finiteSums_shiftClosure_single (nonempty_iso_biprod_truncations hX hd) K.property
  have h₂ : ((singleOf I).shiftClosure ℤ).finiteSums K.obj := by
    refine ObjectProperty.finiteSums_trans ?_ _ h₁
    rintro Y ⟨Y', n, e, hY'⟩
    obtain ⟨F, hF, ⟨i⟩⟩ := singleOf_iff.1 hY'
    have hF' : I.finiteSums F := (coherentModules X).finiteSums_indecomposable k hk hF
    exact .iso _ _ ((shiftFunctor _ n).mapIso i ≪≫ e.symm) (ObjectProperty.finiteSums_map
      (shiftFunctor _ n) (fun Z hZ ↦ ⟨Z, n, Iso.refl _, hZ⟩)
      (ObjectProperty.finiteSums_map S (Q := singleOf I) (fun _ ↦ singleOf_singleFunctor_obj) hF'))
  obtain ⟨_, h₃⟩ := ObjectProperty.finiteSums_fullSubcategory hI
    (fun Y hY ↦ (boundedCoherentDerived X).prop_of_isZero hY) (fun Y Z hY hZ ↦
      (boundedCoherentDerived X).ext_of_isTriangulatedClosed₂ _
        (Pretriangulated.binaryBiproductTriangle_distinguished Y Z) hY hZ) h₂
  refine ObjectProperty.finiteSums_mono ?_ _ h₃
  rintro Y ⟨Y', n, e, hY'⟩
  obtain ⟨F, hF, ⟨i⟩⟩ := singleOf_iff.1 hY'
  let Z : BoundedCoherentDerived X :=
    ⟨Y', (boundedCoherentDerived X).prop_of_iso i (boundedCoherentDerived_single hF.1)⟩
  exact ⟨Z, n, (boundedCoherentDerived X).isoMk
    (e ≪≫ (((boundedCoherentDerived X).ι.commShiftIso n).app Z).symm), hY'⟩

include hX hd in
/-- `Hom(F, G⟦n⟧) = 0` for coherent sheaves `F` and `G` on a regular scheme of dimension `1` and
`n < 0` or `n ≥ 2`. -/
theorem subsingleton_hom_shift_indecomposableCoherent ⦃K L : BoundedCoherentDerived X⦄
    (hK : indecomposableCoherent X K) (hL : indecomposableCoherent X L) (n : ℤ)
    (hn : n < 0 ∨ 2 ≤ n) : Subsingleton (K ⟶ L⟦n⟧) := by
  suffices h : Subsingleton (K.obj ⟶ L.obj⟦n⟧) from
    @Equiv.subsingleton _ _
      (((boundedCoherentDerived X).fullyFaithfulι.homEquiv (X := K) (Y := L⟦n⟧)).trans
        (((boundedCoherentDerived X).ι.commShiftIso n).app L).homToEquiv) h
  obtain ⟨F, hF, ⟨i⟩⟩ := indecomposableCoherent_iff.1 hK
  obtain ⟨G, hG, ⟨j⟩⟩ := indecomposableCoherent_iff.1 hL
  let t := DerivedCategory.TStructure.t (C := X.Modules)
  have hK₁ : t.IsGE K.obj 0 := t.isGE_of_iso i 0
  have hK₂ : t.IsLE K.obj 0 := t.isLE_of_iso i 0
  have hL₁ : t.IsGE L.obj 0 := t.isGE_of_iso j 0
  have hL₂ : t.IsLE L.obj 0 := t.isLE_of_iso j 0
  rcases hn with hn | hn
  · have := t.isGE_shift L.obj 0 n (-n)
    exact ⟨fun f g ↦ (t.zero_of_isLE_of_isGE f 0 (-n) (by lia) hK₂ this).trans
      (t.zero_of_isLE_of_isGE g 0 (-n) (by lia) hK₂ this).symm⟩
  · have := t.isLE_shift L.obj 0 n (-n)
    exact subsingleton_hom_of_isGE_of_isLE hX hd _ _ (-1) K.property
      ((boundedCoherentDerived X).le_shift n _ L.property) (by simpa using hK₁)
      (t.isLE_of_le _ (-n) _ (by lia))

end Coherent

section FullSubcategory

variable {T : Type*} [Category* T] [HasShift T ℤ] [Preadditive T] {Q : ObjectProperty T}
  [Q.IsStableUnderShift ℤ] {Z : Q.FullSubcategory}

/-- A morphism `Z ⟶ Z⟦1⟧` between objects of a full subcategory, as a morphism of the
subcategory. -/
def homShiftOne (e : Z.obj ⟶ Z.obj⟦(1 : ℤ)⟧) : Z ⟶ Z⟦(1 : ℤ)⟧ :=
  ObjectProperty.homMk (e ≫ (Q.ι.commShiftIso (1 : ℤ)).inv.app Z)

/-- If a morphism `f : K ⟶ Z` of the full subcategory satisfies `f ≫ e = 0` in the ambient category,
its composite with `homShiftOne e` is zero in the subcategory. -/
theorem comp_homShiftOne_eq_zero (e : Z.obj ⟶ Z.obj⟦(1 : ℤ)⟧) {K : Q.FullSubcategory} (f : K ⟶ Z)
    (h : f.hom ≫ e = 0) : f ≫ homShiftOne e = 0 :=
  Q.ι.map_injective ((Category.assoc _ _ _).symm.trans ((congr_arg (· ≫ _) h).trans zero_comp))

omit [Preadditive T] in
/-- For `e : Z ⟶ Z⟦1⟧` and a morphism `f : Z ⟶ K` of the full subcategory, the composite of
`homShiftOne e` with `f⟦1⟧` is, in the ambient category, the composite `e ≫ f⟦1⟧`, up to the
isomorphism by which the inclusion of the subcategory commutes with the shift. -/
theorem homShiftOne_comp (e : Z.obj ⟶ Z.obj⟦(1 : ℤ)⟧) {K : Q.FullSubcategory} (f : Z ⟶ K) :
    (homShiftOne e ≫ f⟦(1 : ℤ)⟧').hom =
      (e ≫ f.hom⟦(1 : ℤ)⟧') ≫ (Q.ι.commShiftIso (1 : ℤ)).inv.app K :=
  (Category.assoc _ _ _).trans ((congr_arg (e ≫ ·)
    ((Q.ι.commShiftIso (1 : ℤ)).inv.naturality f).symm).trans (Category.assoc _ _ _).symm)

/-- If `e : Z ⟶ Z⟦1⟧` is not zero, neither is the morphism `homShiftOne e` of the full
subcategory. -/
theorem homShiftOne_ne_zero {e : Z.obj ⟶ Z.obj⟦(1 : ℤ)⟧} (h : e ≠ 0) : homShiftOne e ≠ 0 := by
  intro h'
  have h₁ : e ≫ (Q.ι.commShiftIso (1 : ℤ)).inv.app Z = 0 := congr_arg (fun f ↦ f.hom) h'
  exact h ((cancel_mono _).1 (h₁.trans zero_comp.symm))

end FullSubcategory

section Point

variable {X : Scheme.{u}} [IsNoetherian X] {x : X} [IsDomain (PointRing X x)]
  [IsDiscreteValuationRing (PointRing X x)]

/-- The skyscraper sheaf at `x` with value `𝒪_{X,x} ⧸ (t ^ n)`. If `t` generates the maximal ideal,
it is the structure sheaf `𝒪_{nx}` of the `n`-th infinitesimal neighborhood of `x`, and `𝒪_x` for
`n = 1`.  An abbreviation, so that it is the source and the target of `residueExtension`, which is
defined for the values of any functor in place of `pointSkyscraper X x`. -/
abbrev quotientSkyscraper (t : PointRing X x) (n : ℕ) : X.Modules :=
  (pointSkyscraper X x).obj (ModuleCat.quotientPow (PointRing X x) t n)

omit [IsNoetherian X] in
/-- The skyscraper sheaf at `x` with value the residue field is indecomposable. -/
theorem indecomposable_quotientSkyscraper {t : PointRing X x} (ht : Irreducible t) :
    Indecomposable (quotientSkyscraper t 1) := by
  have : (Ideal.span {t ^ 1}).IsMaximal := by
    rw [pow_one, ← ht.maximalIdeal_eq]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have : IsSimpleModule (PointRing X x) (PointRing X x ⧸ Ideal.span {t ^ 1}) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 this)
  have := Functor.additive_of_preserves_binary_products (pointSkyscraper X x)
  exact (pointSkyscraper X x).indecomposable_obj_of_simple _

/-- An indecomposable coherent sheaf has a projective stalk at the closed point `x`, or it is the
skyscraper sheaf with value `𝒪_{X,x} ⧸ (t ^ (n + 1))` for some `n`. -/
theorem projective_pointStalk_or_nonempty_iso (hx : IsClosed ({x} : Set X)) {t : PointRing X x}
    (ht : Irreducible t) {F : X.Modules} (hF : F.IsCoherent) (hF' : Indecomposable F) :
    Projective ((pointStalk X x).obj F) ∨
      ∃ n : ℕ, Nonempty (quotientSkyscraper t (n + 1) ≅ F) := by
  have : Module.Finite (PointRing X x) ((pointStalk X x).obj F) :=
    DCAG.AlgebraicGeometry.DerivedStalk.module_finite_stalkFunctor_obj_of_isCoherent X F hF x
  refine projective_or_nonempty_iso (pointAdjunction X x) ht hF' fun n s ↦
    exists_pointStalk_map_eq hx F _ (n + 1) ?_ s
  rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow]

/-- An indecomposable coherent sheaf which is not the skyscraper sheaf at `x` has a projective stalk
at `x`, or it is the skyscraper sheaf with value `𝒪_{X,x} ⧸ (t ^ (n + 1))` for some `n`. -/
theorem exists_iso_single_of_indecomposable (hx : IsClosed ({x} : Set X)) {t : PointRing X x}
    (ht : Irreducible t) {K : DerivedCategory X.Modules}
    (hK : singleOf (fun M : X.Modules ↦ M.IsCoherent ∧ Indecomposable M) K)
    (hne : IsEmpty (K ≅ (singleFunctor X.Modules 0).obj (quotientSkyscraper t 1))) :
    ∃ (F : X.Modules) (_ : (singleFunctor X.Modules 0).obj F ≅ K),
      (Projective ((pointStalk X x).obj F) ∨
        ∃ n : ℕ, Nonempty (quotientSkyscraper t (n + 1) ≅ F)) ∧
      IsEmpty (F ≅ quotientSkyscraper t 1) := by
  obtain ⟨F, hF, ⟨i⟩⟩ := singleOf_iff.1 hK
  exact ⟨F, i, projective_pointStalk_or_nonempty_iso hx ht hF.1 hF.2,
    ⟨fun j ↦ hne.elim (i.symm ≪≫ (singleFunctor X.Modules 0).mapIso j)⟩⟩

/-- The composition of a morphism from an indecomposable coherent sheaf, other than the skyscraper
sheaf at `x`, to that skyscraper sheaf with the class of its self-extension is zero. -/
theorem comp_residueExtension_eq_zero_of_indecomposable (hx : IsClosed ({x} : Set X))
    {t : PointRing X x} (ht : Irreducible t) {K : DerivedCategory X.Modules}
    (hK : singleOf (fun M : X.Modules ↦ M.IsCoherent ∧ Indecomposable M) K)
    (hne : IsEmpty (K ≅ (singleFunctor X.Modules 0).obj (quotientSkyscraper t 1)))
    (f : K ⟶ (singleFunctor X.Modules 0).obj (quotientSkyscraper t 1)) :
    f ≫ residueExtension (pointSkyscraper X x) (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) =
      0 := by
  obtain ⟨F, i, hF, hFne⟩ := exists_iso_single_of_indecomposable hx ht hK hne
  obtain ⟨g, hg⟩ := (singleFunctor X.Modules 0).map_surjective (i.hom ≫ f)
  have h := map_comp_residueExtension_eq_zero (pointAdjunction X x) ht hF hFne g
  rw [← cancel_epi i.hom, comp_zero, ← Category.assoc, ← hg]
  exact h

/-- The composition of the class of the self-extension of the skyscraper sheaf at `x` with the shift
of a morphism from it to another indecomposable coherent sheaf is zero. -/
theorem residueExtension_comp_eq_zero_of_indecomposable (hx : IsClosed ({x} : Set X))
    {t : PointRing X x} (ht : Irreducible t) {K : DerivedCategory X.Modules}
    (hK : singleOf (fun M : X.Modules ↦ M.IsCoherent ∧ Indecomposable M) K)
    (hne : IsEmpty (K ≅ (singleFunctor X.Modules 0).obj (quotientSkyscraper t 1)))
    (f : (singleFunctor X.Modules 0).obj (quotientSkyscraper t 1) ⟶ K) :
    residueExtension (pointSkyscraper X x) (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) ≫
      f⟦(1 : ℤ)⟧' = 0 := by
  obtain ⟨F, i, hF, hFne⟩ := exists_iso_single_of_indecomposable hx ht hK hne
  obtain ⟨g, hg⟩ := (singleFunctor X.Modules 0).map_surjective (f ≫ i.inv)
  have h := residueExtension_comp_map_eq_zero (pointAdjunction X x) ht hF
    (eq_zero_of_pointStalk_map_eq_zero hx) hFne g
  rw [← cancel_mono (i.inv⟦(1 : ℤ)⟧'), zero_comp, Category.assoc, ← Functor.map_comp, ← hg]
  exact h

/-- **The transformations `𝟭 ⟶ [1]` of `D^b_coh(X)` attached to a closed point `x`** of a regular
scheme of dimension `1` over a field whose coherent sheaves have finite-dimensional endomorphism
rings.  Let `e₀` be the class of the self-extension of the skyscraper sheaf at `x`.  For every
endomorphism `a` of that sheaf there is a transformation which commutes with the shifts, is `a ≫ e₀`
at the skyscraper sheaf at `x`, and is zero at the other indecomposable coherent sheaves
([CS12, proof of Proposition 2.3]). -/
theorem exists_natTrans_shift_one_quotientSkyscraper (hX : IsRegular X)
    (hd : topologicalKrullDim X = 1) (k : Type*) [Field k] [Linear k X.Modules]
    (hk : ∀ F : X.Modules, F.IsCoherent → FiniteDimensional k (F ⟶ F))
    (hx : IsClosed ({x} : Set X)) {t : PointRing X x} (ht : Irreducible t)
    (hZ : (quotientSkyscraper t 1).IsCoherent)
    (a : (singleFunctor X.Modules 0).obj (quotientSkyscraper t 1) ⟶
      (singleFunctor X.Modules 0).obj (quotientSkyscraper t 1)) :
    ∃ ζ : 𝟭 (BoundedCoherentDerived X) ⟶ shiftFunctor (BoundedCoherentDerived X) (1 : ℤ),
      NatTrans.CommShift ζ ℤ ∧ ζ.app ⟨_, boundedCoherentDerived_single hZ⟩ = homShiftOne
          (a ≫ residueExtension (pointSkyscraper X x)
            (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)) ∧
        ∀ K : BoundedCoherentDerived X, indecomposableCoherent X K →
          IsEmpty (K ≅ ⟨_, boundedCoherentDerived_single hZ⟩) → ζ.app K = 0 := by
  let Z : BoundedCoherentDerived X :=
    ⟨(singleFunctor X.Modules 0).obj (quotientSkyscraper t 1), boundedCoherentDerived_single hZ⟩
  have ht₀ : t ∈ nonZeroDivisors (PointRing X x) := mem_nonZeroDivisors_of_ne_zero ht.ne_zero
  let e₀ : Z.obj ⟶ Z.obj⟦(1 : ℤ)⟧ := residueExtension (pointSkyscraper X x) ht₀
  let e : Z.obj ⟶ Z.obj⟦(1 : ℤ)⟧ := a ≫ e₀
  have hZI : indecomposableCoherent X Z :=
    singleOf_singleFunctor_obj ⟨hZ, indecomposable_quotientSkyscraper ht⟩
  have hne {K : BoundedCoherentDerived X} (h : IsEmpty (K ≅ Z)) : IsEmpty (K.obj ≅ Z.obj) :=
    ⟨fun i ↦ h.elim ((boundedCoherentDerived X).isoMk i)⟩
  have hend (f : Z ⟶ Z) : f ≫ homShiftOne e = homShiftOne e ≫ f⟦(1 : ℤ)⟧' :=
    (boundedCoherentDerived X).ι.map_injective (((Category.assoc _ _ _).symm.trans
      (congr_arg (· ≫ _) (comp_comp_residueExtension (pointSkyscraper X x) ht₀ a f.hom))).trans
        (homShiftOne_comp e f).symm)
  obtain ⟨ζ, hζ, h₁, h₂⟩ := exists_natTrans_shift_one (I := indecomposableCoherent X)
    (fun K ↦ ObjectProperty.idSumFactors_of_finiteSums
      (finiteSums_indecomposableCoherent hX hd k hk K))
    (subsingleton_hom_shift_indecomposableCoherent hX hd) hZI (homShiftOne e) hend
    (fun K hK h f ↦ comp_homShiftOne_eq_zero e f ((Category.assoc _ _ _).symm.trans
      (comp_residueExtension_eq_zero_of_indecomposable hx ht hK (hne h) (f.hom ≫ a))))
    (fun K hK h f ↦ (boundedCoherentDerived X).ι.map_injective ((homShiftOne_comp e f).trans
      ((congr_arg (· ≫ _) ((Category.assoc _ _ _).trans ((congr_arg (a ≫ ·)
        (residueExtension_comp_eq_zero_of_indecomposable hx ht hK (hne h) f.hom)).trans
          comp_zero))).trans zero_comp)))
  exact ⟨ζ, hζ, h₁, h₂⟩

end Point

end AlgebraicGeometry
