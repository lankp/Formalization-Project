/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/DeducingFullyFaithfulness/ResidueFieldSkyscraperCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.DerivedDual
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.Biduality
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.LeftDual
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.Regular
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.HomShift.DerivedShift
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteLengthMatlisDuality.DerivedHomHeart
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteLengthMatlisDuality.MatlisComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RegularLocalNormalizedShift
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularCoherentPerfect
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomModelIndependence
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightUnitorNaturality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPerfect
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.SupportFromRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.SectionsOnASubsingletonSpace
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.SheavesOfModules.UnitStalk
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjects
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FinitePresentationOfSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafAsSheafHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafUnitEvaluation
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricStalkSheaf
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.MoreOnAlgebra.HomComplex.RingEquivTransport
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.ModulesOnSites.Sheaf.GlobalTypesUnderComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Functoriality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.ResidueFieldSkyscraperPushforward
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.StructureSheafCoherent
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Mathlib.RingTheory.Filtration
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.ModulesOnSites.Sheaf.IsIsoLocalCriterion
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.SheavesOfModules.Skyscraper
public import Preliminaries.SheavesOfModules.StalkExactness
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The residue-field skyscraper at a closed point: coherence, support and Matlis self-duality

Let `X` be a scheme and `x ∈ X` a closed point. This file supplies the three facts about the
skyscraper `𝒪_x = AlgebraicGeometry.residueFieldSkyscraperSheaf X x` with value `κ(x)` that
[Stacks, Tag 0G02] asks of a module supported at `x`, so that it can be applied to `F = F' = 𝒪_x`
in the proof of [Stacks, Tag 0G03] (1):

* `𝒪_x` is coherent when `X` is locally Noetherian;
* `𝒪_x` is supported on `{x}`;
* the stalk `κ(x)` of `𝒪_x` is Matlis dual to itself.

## Main results

* `AlgebraicGeometry.isIso_unitToResidueFieldSkyscraperSheaf`: on a reduced scheme with one point
  the residue-field skyscraper is the structure sheaf.
* `AlgebraicGeometry.isCoherent_residueFieldSkyscraperSheaf`: coherence at a closed point of a
  locally Noetherian scheme.

## Implementation notes

*Matlis duality of simple modules.* For an injective hull `i : κ ⟶ E` of the residue field and a
simple module `N`, every map `N ⟶ E` lands in the image of `i`, since that image is a simple
submodule meeting every nonzero submodule of `E`. So `Hom(N, E) ≅ Hom(N, κ) ≅ End(κ) ≅ κ` is
simple, and two simple modules over a local ring are both isomorphic to `κ`.

*Coherence.* The closed immersion `i : Spec κ(x) ⟶ X` is finite, and `i_*` of the
residue-field skyscraper of `Spec κ(x)` is `𝒪_x`
(`AlgebraicGeometry.pushforwardResidueFieldSkyscraperIso`).
On the reduced one-point scheme `Spec κ(x)` the stalk ring is a field, so the map from the
structure sheaf to the residue-field skyscraper adjoint to the quotient map is an isomorphism on
the only stalk, hence an isomorphism; and the direct image of a coherent quasi-coherent module
along a finite morphism into a locally Noetherian scheme is coherent ([Stacks, Tag 01Y6]).

## References

* [Stacks Project, Tag 0G02](https://stacks.math.columbia.edu/tag/0G02)
* [Stacks Project, Tag 0G03](https://stacks.math.columbia.edu/tag/0G03)
* [Stacks Project, Tag 08Y2](https://stacks.math.columbia.edu/tag/08Y2)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- The quotient map from a ring onto the residue field at a prime ideal, as a morphism of
modules. -/
def toResidueFieldModuleCat {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ModuleCat.of R R ⟶ residueFieldModuleCat p :=
  ModuleCat.ofHom (Algebra.linearMap R p.ResidueField)

/-- At a maximal ideal which is zero, the quotient map onto the residue field is bijective. -/
theorem bijective_toResidueFieldModuleCat {R : Type u} [CommRing R] (p : Ideal R) [p.IsMaximal]
    (hp : p = ⊥) : Function.Bijective (toResidueFieldModuleCat p).hom := by
  have h := Ideal.bijective_algebraMap_quotient_residueField p
  have hmk : Function.Bijective (Ideal.Quotient.mk p) := by
    refine ⟨fun a b hab => ?_, Ideal.Quotient.mk_surjective⟩
    rw [Ideal.Quotient.eq, hp, Ideal.mem_bot, sub_eq_zero] at hab
    exact hab
  exact h.comp hmk

/-- At a maximal ideal which is zero, the quotient map onto the residue field is an isomorphism
of modules. -/
theorem isIso_toResidueFieldModuleCat {R : Type u} [CommRing R] (p : Ideal R) [p.IsMaximal]
    (hp : p = ⊥) : IsIso (toResidueFieldModuleCat p) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_toResidueFieldModuleCat p hp)

/-- The quotient map from the stalk ring at `x` onto the residue field `κ(x)`, as a linear map. -/
def stalkRingToResidueField (X : Scheme.{u}) (x : X) :
    ModuleCat.of (ToType (DCAG.StalkRingComparison.stalkRing X x))
        (ToType (DCAG.StalkRingComparison.stalkRing X x)) ⟶
      residueFieldStalkModule X x :=
  toResidueFieldModuleCat _

/-- The morphism `𝒪_X ⟶ 𝒪_x` from the structure sheaf to the residue-field skyscraper at `x`,
adjoint to the quotient map of the stalk at `x` onto `κ(x)`. -/
def unitToResidueFieldSkyscraperSheaf (X : Scheme.{u}) (x : X) :
    SheafOfModules.unit X.ringCatSheaf ⟶ residueFieldSkyscraperSheaf X x :=
  SheafOfModules.stalkSkyscraperUp X.ringCatSheaf x _ (residueFieldStalkModule X x)
    ((SheafOfModules.unitStalkIso X.ringCatSheaf x).hom ≫ stalkRingToResidueField X x)

/-- On a reduced scheme with one point the stalk ring at that point is a field, so its maximal
ideal is zero. -/
theorem maximalIdeal_stalkRing_eq_bot (Z : Scheme.{u}) [Subsingleton Z] [IsReduced Z] (z : Z) :
    IsLocalRing.maximalIdeal (ToType (DCAG.StalkRingComparison.stalkRing Z z)) = ⊥ := by
  have hmax : IsMax z := fun b _ => (Subsingleton.elim b z).le
  have hfield : IsField (Z.presheaf.stalk z) := isField_stalk_of_isMax hmax
  have hfield' : IsField (ToType (DCAG.StalkRingComparison.stalkRing Z z)) :=
    MulEquiv.isField hfield (DCAG.StalkRingComparison.stalkRingEquiv Z z).toMulEquiv
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mp hfield'

/-- **On a reduced scheme with one point the residue-field skyscraper is the structure sheaf**:
the map `𝒪_Z ⟶ 𝒪_z` adjoint to the quotient map onto `κ(z)` is an isomorphism, because there is
only the one stalk to check and there the stalk ring is a field. -/
theorem isIso_unitToResidueFieldSkyscraperSheaf (Z : Scheme.{u}) [Subsingleton Z] [IsReduced Z]
    (z : Z) : IsIso (unitToResidueFieldSkyscraperSheaf Z z) := by
  rw [SheafOfModules.isIso_iff_isIso_stalkMap]
  intro y
  obtain rfl : y = z := Subsingleton.elim _ _
  have : IsIso (stalkRingToResidueField Z y) :=
    isIso_toResidueFieldModuleCat _ (maximalIdeal_stalkRing_eq_bot Z y)
  have h : SheafOfModules.stalkMap Z.ringCatSheaf y (unitToResidueFieldSkyscraperSheaf Z y) =
      ((SheafOfModules.unitStalkIso Z.ringCatSheaf y).hom ≫ stalkRingToResidueField Z y) ≫
        (SheafOfModules.skyscraperStalkIsoObj Z.ringCatSheaf y _).inv :=
    (Iso.eq_comp_inv _).mpr (SheafOfModules.stalkSkyscraperDown_up Z.ringCatSheaf y _ _ _)
  rw [h]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' (Iso.isIso_hom _) this) (Iso.isIso_inv _)

/-- **The residue-field skyscraper at a closed point of a locally Noetherian scheme is
coherent.** It is the direct image of the residue-field skyscraper on `Spec κ(x)` along the
closed immersion `Spec κ(x) ⟶ X`, and on the one-point reduced scheme `Spec κ(x)` that skyscraper
is the structure sheaf; the direct image of a coherent module along a finite morphism into a
locally Noetherian scheme is coherent ([Stacks, Tag 01Y6]). -/
@[ega "IV 11.9.11" "special case", ega "IV 3.2.9" "special case"]
theorem isCoherent_residueFieldSkyscraperSheaf (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X)
    (hx : IsClosed ({x} : Set X)) : (residueFieldSkyscraperSheaf X x).IsCoherent := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : Subsingleton (Spec (X.residueField x)) := by
    have : Subsingleton (PrimeSpectrum (X.residueField x)) := inferInstance
    infer_instance
  let p : Spec (X.residueField x) := IsLocalRing.closedPoint (X.residueField x)
  have hp : (X.fromSpecResidueField x).base p = x := Scheme.fromSpecResidueField_apply x p
  have := isIso_unitToResidueFieldSkyscraperSheaf (Spec (X.residueField x)) p
  have : (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isCoherent_unit _
  let e : residueFieldSkyscraperSheaf X x ≅
      (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
        (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf) :=
    eqToIso (by rw [hp]) ≪≫
      (pushforwardResidueFieldSkyscraperIso (X.fromSpecResidueField x) p).symm ≪≫
      (Scheme.Modules.pushforward (X.fromSpecResidueField x)).mapIso
        (asIso (unitToResidueFieldSkyscraperSheaf (Spec (X.residueField x)) p)).symm
  have : IsFinite (X.fromSpecResidueField x) := inferInstance
  have : ((Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
      (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf)).IsCoherent :=
    DCAG.AlgebraicGeometry.PushforwardCoherent.pushforward_isCoherent_of_isFinite
      (X.fromSpecResidueField x) _
  exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e

end AlgebraicGeometry

end
