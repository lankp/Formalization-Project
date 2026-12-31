/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocallyProjectiveCoherentImage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.SheavesOfModules.PicardBaseChange.InversePairing
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Abelian
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentImageBaseIso.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageCoherentLocal
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.ProjectiveMorphism
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Locality
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.EmbeddedPoints.SupportStalk
public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.SchemeTheoreticSupport.Basic
public import SchemeTheory.Divisors.TwistedSheaf.DifferenceSequences
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneratedSmall
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# Higher direct images along projective morphisms

Let `g : Y ⟶ T` be a projective morphism to a locally Noetherian scheme.  The higher direct images
of a coherent module are coherent.

## Main results

* `isCoherent_rightDerived_of_isProjectiveMorphism`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01WF, 02O4
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open DCAG.ProjCoherentCohomologyFinite DCAG.AlgebraicGeometry.CoherentImageBaseIso

universe u

namespace AlgebraicGeometry

/-- A morphism isomorphic to a projective morphism is projective. -/
private theorem isProjectiveMorphism_of_arrow_iso {X Y X' Y' : Scheme.{u}} {g : X ⟶ Y}
    {g' : X' ⟶ Y'} (e : Arrow.mk g ≅ Arrow.mk g') (hg : IsProjectiveMorphism g) :
    IsProjectiveMorphism g' :=
  hg.of_iso (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) (Arrow.w e.hom)

/-- The restriction of a projective morphism to an open of the target is projective. -/
theorem IsProjectiveMorphism.restrict {X Y : Scheme.{u}} {g : X ⟶ Y}
    (hg : IsProjectiveMorphism g) (V : Y.Opens) : IsProjectiveMorphism (g ∣_ V) := by
  have h1 := isProjectiveMorphism_of_arrow_iso (morphismRestrictOpensRange g V.ι).symm
    (hg.baseChange V.ι)
  exact isProjectiveMorphism_of_arrow_iso
    (morphismRestrictEq g (Scheme.Opens.opensRange_ι V)) h1

namespace LocallyProjectiveCoherentImage

/-- The higher direct images of a coherent module along a projective morphism to an affine
Noetherian scheme are coherent. -/
theorem isCoherent_rightDerived_of_isProjectiveMorphism_affineBase {T : Scheme.{u}} [IsAffine T]
    [IsLocallyNoetherian T] {Y : Scheme.{u}} (g : Y ⟶ T) (hg : IsProjectiveMorphism g)
    (G : Y.Modules) (hG : G.IsCoherent) (q : ℕ) :
    (((Scheme.Modules.pushforward g).rightDerived q).obj G).IsCoherent := by
  have hproper : IsProper g := isProper_of_isProjectiveMorphism g hg
  have := hG
  have hGqc : G.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent G
  have hNoeth : IsNoetherianRing ↥(Γ(T, ⊤)) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T⟩
  have hLNS : IsLocallyNoetherian (Spec (Γ(T, ⊤))) := inferInstance
  have hg' : IsProjectiveMorphism (g ≫ T.isoSpec.hom) :=
    IsProjectiveMorphism.of_iso (Iso.refl Y) T.isoSpec (by simp) hg
  exact (isCoherent_rightDerived_comp_isIso_iff g T.isoSpec G q).1
    (isCoherent_rightDerived_of_isProjectiveMorphism ↥(Γ(T, ⊤)) (g ≫ T.isoSpec.hom) hg' G hG q)

/-- The higher direct images of a coherent module along a projective morphism to a locally
Noetherian scheme are coherent. -/
theorem isCoherent_rightDerived_of_isProjectiveMorphism {Y T : Scheme.{u}} (g : Y ⟶ T)
    [IsLocallyNoetherian T] (hg : IsProjectiveMorphism g) (G : Y.Modules) (hG : G.IsCoherent)
    (q : ℕ) :
    (((Scheme.Modules.pushforward g).rightDerived q).obj G).IsCoherent := by
  have := hG
  refine AlgebraicGeometry.Scheme.Modules.isCoherent_rightDerived_pushforward_of_iSup_eq_top g G q
    (fun j : T.affineCover.I₀ ↦ (T.affineCover.f j).opensRange)
    T.affineCover.iSup_opensRange ?_
  intro j
  have hAff : IsAffine ((T.affineCover.f j).opensRange).toScheme := isAffineOpen_opensRange _
  exact isCoherent_rightDerived_of_isProjectiveMorphism_affineBase
    (g ∣_ (T.affineCover.f j).opensRange) (hg.restrict _) _
    (AlgebraicGeometry.Modules.isCoherent_restrict G _) q

end LocallyProjectiveCoherentImage

end AlgebraicGeometry
