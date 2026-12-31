/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/LocallyProjectivePurity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPrecomposition
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Basic
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.ClosedFibreAssociatedPrimes
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ImpurityAscent
public import SchemeTheory.MoreOnMorphisms.AffineCohomologyVanishing.InternalHom
public import SchemeTheory.MorphismsOfSchemes.AssociatedPointsPullback
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.LocallyProjectivePullback
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
import SchemeTheory.Schemes.AffineOpenResidueField

/-!
# Purity of modules with locally projective direct image

## Main results

* `AlgebraicGeometry.isUniversallyPureRelative_of_pushforward_isLocallyProjective`: let `f : X ⟶ S`
  be affine and of finite type. A quasi-coherent module of finite type on `X` with locally
  projective direct image is universally pure relative to `S`.

## References

* [Stacks Project, Tag 05K6](https://stacks.math.columbia.edu/tag/05K6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `S` be an algebra of finite type over a local ring `R` and `N` a finite `S`-module,
projective over `R`.  Every prime ideal in the relative assassin of `N` is contained in a prime
ideal over the maximal ideal of `R`. -/
private theorem exists_le_comap_eq_closedPoint {R S N : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing R] [Algebra.FiniteType R S] [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] [Module.Projective R N] [Module.Finite S N]
    {q : PrimeSpectrum S} (hq : q ∈ Module.relativeAssassin R S N) :
    ∃ z : PrimeSpectrum S,
      q ≤ z ∧ PrimeSpectrum.comap (algebraMap R S) z = IsLocalRing.closedPoint R := by
  let I : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  let _ : Algebra (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ I) := (Ideal.quotientMap I (algebraMap R S)
    Ideal.le_comap_map).toAlgebra
  have : IsScalarTower R (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ I) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have := Algebra.FiniteType.isNoetherianRing (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ I)
  obtain ⟨m, hm⟩ := Module.mem_relativeAssassin_iff.mp hq
  obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal _
    (DCAG.PureModules.associatedPrime_add_map_maximalIdeal_ne_top R S N q
      ⟨q.2, m, by rwa [Submodule.colon_span]⟩)
  refine ⟨⟨M, hM.isPrime⟩, le_sup_left.trans hqM, PrimeSpectrum.ext ?_⟩
  exact ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (Ideal.comap_ne_top _ hM.ne_top)
    (Ideal.map_le_iff_le_comap.mp (le_sup_right.trans hqM))).symm

/-- Let `f : X ⟶ T` be a morphism to an affine scheme with local ring of functions.  If a prime
ideal `z` of the functions of `X` lies over the maximal ideal, then every point of `T` specializes
to the image of the point of `X` given by `z`. -/
private theorem specializes_apply_fromSpec {X T : Scheme.{u}} (f : X ⟶ T) [IsAffine T]
    [IsAffineHom f] [IsLocalRing Γ(T, ⊤)] {z : PrimeSpectrum Γ(X, f ⁻¹ᵁ ⊤)}
    (hz : PrimeSpectrum.comap (f.appLE ⊤ _ le_rfl).hom z = IsLocalRing.closedPoint Γ(T, ⊤))
    (t : T) : t ⤳ f (((isAffineOpen_top T).preimage f).fromSpec z) := by
  have hT := isAffineOpen_top T
  have hX := hT.preimage f
  have hzX : hX.primeIdealOf ⟨hX.fromSpec z, Set.mem_univ _⟩ = z :=
    hX.fromSpec.isOpenEmbedding.injective (hX.fromSpec_primeIdealOf _)
  have h : hT.primeIdealOf ⟨f (hX.fromSpec z), Set.mem_univ _⟩ = IsLocalRing.closedPoint _ := by
    rw [← hz, ← IsAffineOpen.comap_primeIdealOf_appLE ⊤ hT _ hX le_rfl (Set.mem_univ _), hzX]
  have ht := (IsLocalRing.specializes_closedPoint
    (hT.primeIdealOf ⟨t, Set.mem_univ _⟩)).map hT.fromSpec.continuous
  rwa [← h, hT.fromSpec_primeIdealOf, hT.fromSpec_primeIdealOf] at ht

/-- Let `T` be an affine scheme with local ring of functions and `t` a point to which every point
specializes.  If the module on `X_T` has locally projective direct image on `T` and `X ⟶ S` is
affine, then there is no impurity over `T` at `t`. -/
private theorem not_isImpurity_of_isLocalRing (P : PrePureSituation.{u})
    (D : ImpurityDiagram P) [IsAffineHom P.f] [IsAffine D.T] [IsLocalRing Γ(D.T, ⊤)]
    (ht : ∀ y, y ⤳ D.t) (hloc : Scheme.Modules.IsLocallyProjective
      ((Scheme.Modules.pushforward D.toT).obj (D.pulledBack P))) :
    ¬ IsImpurity P D := by
  intro hD
  have : IsAffineHom D.toT := MorphismProperty.of_isPullback D.isPullback inferInstance
  have : IsAffine D.X_T := isAffine_of_isAffineHom D.toT
  have : LocallyOfFiniteType D.toT := MorphismProperty.of_isPullback D.isPullback inferInstance
  have : (D.pulledBack P).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType D.toX.toLRSHom.toShHom P.F
  have hT := isAffineOpen_top D.T
  have hX := hT.preimage D.toT
  let _ : Algebra Γ(D.T, ⊤) Γ(D.X_T, D.toT ⁻¹ᵁ ⊤) := (D.toT.appLE ⊤ _ le_rfl).hom.toAlgebra
  let _ : Module Γ(D.T, ⊤) Γ(D.pulledBack P, D.toT ⁻¹ᵁ ⊤) :=
    Module.compHom _ (D.toT.appLE ⊤ _ le_rfl).hom
  have : IsScalarTower Γ(D.T, ⊤) Γ(D.X_T, D.toT ⁻¹ᵁ ⊤) Γ(D.pulledBack P, D.toT ⁻¹ᵁ ⊤) :=
    .of_compHom _ _ _
  have : Algebra.FiniteType Γ(D.T, ⊤) Γ(D.X_T, D.toT ⁻¹ᵁ ⊤) := D.toT.finiteType_appLE hT hX le_rfl
  have : Module.Finite Γ(D.X_T, D.toT ⁻¹ᵁ ⊤) Γ(D.pulledBack P, D.toT ⁻¹ᵁ ⊤) :=
    moduleFinite_sections_on_affine _ _ hX
  have : Module.Projective Γ(D.T, ⊤) Γ(D.pulledBack P, D.toT ⁻¹ᵁ ⊤) :=
    (congrArg (fun φ : Γ(D.T, ⊤) ⟶ Γ(D.X_T, D.toT ⁻¹ᵁ ⊤) ↦ @Module.Projective Γ(D.T, ⊤) _
      Γ(D.pulledBack P, D.toT ⁻¹ᵁ ⊤) _ (Module.compHom _ φ.hom)) D.toT.appLE_eq_app).mpr
      (hloc ⊤ hT)
  obtain ⟨z, hz, hzT⟩ := exists_le_comap_eq_closedPoint
    ((mem_relativeAssassin_sections_iff_of_locallyNoetherian_fibers D.toT (D.pulledBack P) _ _
      hX hT le_rfl (isLocallyNoetherian_fiber_of_locallyOfFiniteType D.toT)
      (Set.mem_univ D.xi)).mpr hD.1)
  have hx : D.xi ⤳ hX.fromSpec z := by
    simpa only [hX.fromSpec_primeIdealOf] using
      ((PrimeSpectrum.le_iff_specializes _ _).mp hz).map hX.fromSpec.continuous
  refine Set.eq_empty_iff_forall_notMem.mp hD.2 _ ⟨hx.mem_closure, ?_⟩
  rw [D.toT.range_fiberι]
  exact ((ht _).antisymm (specializes_apply_fromSpec D.toT hzT D.t)).eq

/-- Let `f : X ⟶ S` be affine and of finite type.  A quasi-coherent module of finite type on `X`
with locally projective direct image is universally pure relative to `S`. -/
@[stacks 05K6]
theorem isUniversallyPureRelative_of_pushforward_isLocallyProjective
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [IsAffineHom f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent]
    (hF : Scheme.Modules.IsLocallyProjective ((Scheme.Modules.pushforward f).obj F)) :
    IsUniversallyPureRelative f F := by
  intro s D hD
  let h := D.T.fromSpecStalk D.t
  have : Flat h := flat_fromSpecStalk D.T D.t
  obtain ⟨v', hv', y, hy, hE⟩ := exists_isImpurity_restrict hD h Scheme.fromSpecStalk_closedPoint
  let E := D.restrict h hv' Scheme.fromSpecStalk_closedPoint hy
  have : IsLocalRing Γ(E.T, ⊤) :=
    (Scheme.ΓSpecIso (D.T.presheaf.stalk D.t)).commRingCatIsoToRingEquiv.symm.isLocalRing
  exact not_isImpurity_of_isLocalRing _ E (fun y ↦ IsLocalRing.specializes_closedPoint y)
    (Scheme.Modules.isLocallyProjective_of_iso
      (DCAG.AlgebraicGeometry.AffineBaseChangeIso.baseChangeIso E.toX E.toT f E.g
        E.isPullback ‹_› F ‹_›) (pullback_isLocallyProjective _ _ hF)) hE

end AlgebraicGeometry
