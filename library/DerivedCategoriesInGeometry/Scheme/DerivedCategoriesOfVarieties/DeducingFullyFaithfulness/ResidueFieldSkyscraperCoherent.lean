/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/DeducingFullyFaithfulness/
ResidueFieldSkyscraperCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularCoherentPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.ResidueFieldSkyscraperPushforward
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RegularLocalNormalizedShift
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.SectionsOnASubsingletonSpace
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedRestrictionToOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafUnitEvaluation
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightUnitorNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjects
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.ModulesOnSites.Sheaf.GlobalTypesUnderComparison
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.IsIsoLocalCriterion
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricStalkSheaf
public import Preliminaries.SheavesOfModules.UnitStalk
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic

/-!
# The skyscraper sheaf of the residue field at a closed point is coherent

Let `X` be a locally Noetherian scheme and `x` a closed point of `X`. The skyscraper sheaf `𝒪_x`
with value `κ(x)` is coherent: it is the direct image of the structure sheaf of `Spec κ(x)`.

## Main definitions

* `AlgebraicGeometry.unitToResidueFieldSkyscraperSheaf`: the morphism `𝒪_X ⟶ 𝒪_x`.

## Main results

* `AlgebraicGeometry.isIso_unitToResidueFieldSkyscraperSheaf`: it is an isomorphism on a reduced
  scheme with one point.
* `AlgebraicGeometry.isCoherent_residueFieldSkyscraperSheaf`: the coherence.

## References

* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- The map from a ring to the residue field of a prime ideal, as a morphism of modules. -/
def toResidueFieldModuleCat {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ModuleCat.of R R ⟶ residueFieldModuleCat p :=
  ModuleCat.ofHom (Algebra.linearMap R p.ResidueField)

/-- If the zero ideal is maximal, the map to its residue field is bijective. -/
theorem bijective_toResidueFieldModuleCat {R : Type u} [CommRing R] (p : Ideal R) [p.IsMaximal]
    (hp : p = ⊥) : Function.Bijective (toResidueFieldModuleCat p).hom := by
  have h := Ideal.bijective_algebraMap_quotient_residueField p
  have hmk : Function.Bijective (Ideal.Quotient.mk p) := by
    refine ⟨fun a b hab ↦ ?_, Ideal.Quotient.mk_surjective⟩
    rw [Ideal.Quotient.eq, hp, Ideal.mem_bot, sub_eq_zero] at hab
    exact hab
  exact h.comp hmk

/-- If the zero ideal is maximal, the map to its residue field is an isomorphism of modules. -/
theorem isIso_toResidueFieldModuleCat {R : Type u} [CommRing R] (p : Ideal R) [p.IsMaximal]
    (hp : p = ⊥) : IsIso (toResidueFieldModuleCat p) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_toResidueFieldModuleCat p hp)

/-- The map from the stalk ring at `x` to `κ(x)`, as a linear map. -/
def stalkRingToResidueField (X : Scheme.{u}) (x : X) :
    ModuleCat.of (ToType (DCAG.StalkRingComparison.stalkRing X x))
        (ToType (DCAG.StalkRingComparison.stalkRing X x)) ⟶
      residueFieldStalkModule X x :=
  toResidueFieldModuleCat _

/-- The morphism `𝒪_X ⟶ 𝒪_x` adjoint to the map from the stalk at `x` to `κ(x)`. -/
def unitToResidueFieldSkyscraperSheaf (X : Scheme.{u}) (x : X) :
    SheafOfModules.unit X.ringCatSheaf ⟶ residueFieldSkyscraperSheaf X x :=
  SheafOfModules.stalkSkyscraperUp X.ringCatSheaf x _ (residueFieldStalkModule X x)
    ((SheafOfModules.unitStalkIso X.ringCatSheaf x).hom ≫ stalkRingToResidueField X x)

/-- The stalk ring of a reduced scheme with one point has maximal ideal zero. -/
theorem maximalIdeal_stalkRing_eq_bot (Z : Scheme.{u}) [Subsingleton Z] [IsReduced Z] (z : Z) :
    IsLocalRing.maximalIdeal (ToType (DCAG.StalkRingComparison.stalkRing Z z)) = ⊥ := by
  have hmax : IsMax z := fun b _ ↦ (Subsingleton.elim b z).le
  have hfield : IsField (Z.presheaf.stalk z) := isField_stalk_of_isMax hmax
  have hfield' : IsField (ToType (DCAG.StalkRingComparison.stalkRing Z z)) :=
    MulEquiv.isField hfield (DCAG.StalkRingComparison.stalkRingEquiv Z z).toMulEquiv
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mp hfield'

/-- On a reduced scheme with one point `z`, the morphism `𝒪_Z ⟶ 𝒪_z` is an isomorphism. -/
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

/-- The skyscraper sheaf `𝒪_x` at a closed point `x` is the direct image of the structure sheaf of
`Spec κ(x)`. -/
theorem nonempty_residueFieldSkyscraperSheaf_iso_pushforward_unit (X : Scheme.{u}) (x : X)
    (hx : IsClosed ({x} : Set X)) :
    Nonempty (residueFieldSkyscraperSheaf X x ≅
      (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
        (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf)) := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : Subsingleton (Spec (X.residueField x)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (X.residueField x)))
  let p : Spec (X.residueField x) := IsLocalRing.closedPoint (X.residueField x)
  have hp : (X.fromSpecResidueField x).base p = x := Scheme.fromSpecResidueField_apply x p
  have := isIso_unitToResidueFieldSkyscraperSheaf (Spec (X.residueField x)) p
  have h : residueFieldSkyscraperSheaf X x =
      residueFieldSkyscraperSheaf X ((X.fromSpecResidueField x).base p) := by rw [hp]
  exact ⟨eqToIso h ≪≫
    (pushforwardResidueFieldSkyscraperIso (X.fromSpecResidueField x) p).symm ≪≫
    (Scheme.Modules.pushforward (X.fromSpecResidueField x)).mapIso
      (asIso (unitToResidueFieldSkyscraperSheaf (Spec (X.residueField x)) p)).symm⟩

/-- The skyscraper sheaf of the residue field at a closed point of a locally Noetherian scheme is
coherent. See also [EGA, IV 11.9.11], [EGA, IV 3.2.9]. -/
theorem isCoherent_residueFieldSkyscraperSheaf (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X)
    (hx : IsClosed ({x} : Set X)) : (residueFieldSkyscraperSheaf X x).IsCoherent := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _
  obtain ⟨e⟩ := nonempty_residueFieldSkyscraperSheaf_iso_pushforward_unit X x hx
  have : IsFinite (X.fromSpecResidueField x) := inferInstance
  have : ((Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
      (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf)).IsCoherent :=
    DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite
      (X.fromSpecResidueField x) _
  exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e

end AlgebraicGeometry
