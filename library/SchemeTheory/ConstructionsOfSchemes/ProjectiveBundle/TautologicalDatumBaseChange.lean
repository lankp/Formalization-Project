/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TautologicalDatumBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.SheavesOfModules.StalkTensor
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChangeDegreeOne
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullbackIso
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.ConstructionsOfSchemes.CompactOpenSuperset
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.Meromorphic.DenominatorRule
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.Divisors.ProjectiveBundle.SectionsBaseChange
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change of the twisting sheaf of a projective bundle

Let `g : X' ⟶ X` be a morphism of schemes, `ℰ` a quasi-coherent sheaf on `X`, `ℰ'` one on `X'` and
`ℰ' ≅ g^* ℰ`. The inverse image of `𝒪(1)` under the morphism `b : ℙ(ℰ') ⟶ ℙ(ℰ)` is `𝒪(1)`.

## Main definitions

* `DCAG.RelativeProj.symTwistBaseChangeIso`: the isomorphism for the relative `Proj` of the
  symmetric algebras.
* `DCAG.RelativeProj.tautologicalDatumTwistBaseChangeIso`: the isomorphism `b^* 𝒪(1) ≅ 𝒪(1)` on
  `ℙ(ℰ')`.

## Main results

* `DCAG.Modules.squarePaste_coherence`: the comparisons of inverse images of modules agree on two
  commutative squares side by side.
* `DCAG.RelativeProj.symTwistBaseChangeIso_spec`: the isomorphism carries the inverse image of the
  tautological quotient of `ℰ` to that of `ℰ'`.

## References

* [Stacks, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SymGraded

universe u

namespace DCAG.Modules

variable {P' P S S' Z Z' : Scheme.{u}}

/-- Let the commutative square `b ≫ π = p ≫ g` be composed of `b ≫ s = s' ≫ r` and `r ≫ t = q ≫ g`,
with `s ≫ t = π` and `s' ≫ q = p`. The two isomorphisms from `b^* s^* t^* M` to `(p ≫ g)^* M`,
through the outer square and through the two inner ones, are equal. -/
theorem squarePaste_coherence (b : P' ⟶ P) (s : P ⟶ S) (t : S ⟶ Z) (s' : P' ⟶ S')
    (r : S' ⟶ S) (q : S' ⟶ Z') (g : Z' ⟶ Z) (hb : b ≫ s = s' ≫ r) (hr : r ≫ t = q ≫ g)
    (π : P ⟶ Z) (hs : s ≫ t = π) (p : P' ⟶ Z') (hq : s' ≫ q = p)
    (hbp : b ≫ π = p ≫ g) (M : Z.Modules) :
    (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackComp s t).hom.app M) ≫
        (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackCongr hs).hom.app M) ≫
        (Scheme.Modules.pullbackComp b π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hbp).hom.app M =
      (Scheme.Modules.pullbackComp b s).hom.app ((Scheme.Modules.pullback t).obj M) ≫
        (Scheme.Modules.pullbackCongr hb).hom.app ((Scheme.Modules.pullback t).obj M) ≫
        (Scheme.Modules.pullbackComp s' r).inv.app ((Scheme.Modules.pullback t).obj M) ≫
        (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp r t).hom.app M) ≫
        (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackCongr hr).hom.app M) ≫
        (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp q g).inv.app M) ≫
        (Scheme.Modules.pullbackComp s' q).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hq).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp p g).hom.app M := by
  have he : (s' ≫ r) ≫ t = p ≫ g := by
    rw [Category.assoc, hr, ← Category.assoc, hq]
  have h1 := pullbackComp_congr_assoc b s t (s' ≫ r) hb π hs (p ≫ g) he M
  have h2 := pullbackComp_congr_assoc s' r t (s' ≫ r) rfl (q ≫ g) hr (p ≫ g) he M
  have h3 := pullbackComp_congr_assoc s' q g p hq (q ≫ g) rfl (p ≫ g) rfl M
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl,
    NatTrans.id_app, Category.comp_id, Functor.map_comp, Category.assoc] at h1 h2 h3 ⊢
  rw [h1]
  refine whisker_eq _ (whisker_eq _ ?_)
  rw [← h3]
  have hcancel : (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp q g).inv.app M) ≫
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp q g).hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, (Scheme.Modules.pullback s').map_id]
  rw [reassoc_of% hcancel, h2, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

end DCAG.Modules

namespace DCAG.RelativeProj

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  (E' : X'.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The morphisms `ℙ(ℰ') ⟶ ℙ(ℰ)` for the two presentations of the projective bundle commute with the
isomorphisms of the presentations. -/
@[reassoc] theorem projectiveBundleBaseChange_comp_bundlePresentationIso_inv :
    projectiveBundleBaseChange g E E' hE ≫ (bundlePresentationIso E).inv =
      (bundlePresentationIso E').inv ≫
        DCAG.ProjectiveBundle.baseChangeHom g E (isQuasicoherentPieces_of_isQuasicoherent E)
          E' (isQuasicoherentPieces_of_isQuasicoherent E') hE := by
  change projectiveBundleBaseChange g E E' hE ≫
      (DCAG.ProjectiveBundle.presentationIso E
        (isQuasicoherentPieces_of_isQuasicoherent E)).inv =
    (DCAG.ProjectiveBundle.presentationIso E'
        (isQuasicoherentPieces_of_isQuasicoherent E')).inv ≫
      DCAG.ProjectiveBundle.baseChangeHom g E (isQuasicoherentPieces_of_isQuasicoherent E)
        E' (isQuasicoherentPieces_of_isQuasicoherent E') hE
  rw [DCAG.ProjectiveBundle.baseChangeHom, Iso.inv_hom_id_assoc]

/-- The isomorphism `h^* 𝒪(1) ≅ 𝒪(1)` for the morphism `h` from the relative `Proj` of `Sym ℰ'` to
that of `Sym ℰ`. -/
@[ega "II 4.1.3" "(1), special case"]
def symTwistBaseChangeIso :
    (Scheme.Modules.pullback
          (DCAG.ProjectiveBundle.baseChangeHom g E
            (isQuasicoherentPieces_of_isQuasicoherent E) E'
            (isQuasicoherentPieces_of_isQuasicoherent E') hE)).obj
        (DCAG.ProjectiveBundleSplitting.tautologicalTwist E
          (isQuasicoherentPieces_of_isQuasicoherent E)) ≅
      DCAG.ProjectiveBundleSplitting.tautologicalTwist E'
        (isQuasicoherentPieces_of_isQuasicoherent E') :=
  DCAG.Chow.GenuineChern.twistPullbackIso g (isQuasicoherentPieces_of_isQuasicoherent E)
    (isQuasicoherentPieces_of_isQuasicoherent E') hE.inv _
    (DCAG.ProjectiveBundle.baseChangeHom_toBase g E
      (isQuasicoherentPieces_of_isQuasicoherent E) E'
      (isQuasicoherentPieces_of_isQuasicoherent E') hE)
    (DCAG.ProjectiveBundle.exists_chart_baseChangeHom g E
      (isQuasicoherentPieces_of_isQuasicoherent E) E'
      (isQuasicoherentPieces_of_isQuasicoherent E') hE)

/-- The isomorphism `DCAG.RelativeProj.symTwistBaseChangeIso` carries the inverse image of the
tautological quotient of `ℰ` to the tautological quotient of `ℰ'`. -/
@[reassoc] theorem symTwistBaseChangeIso_spec :
    DCAG.Chow.GenuineChern.twistQuotientPullback g
          (isQuasicoherentPieces_of_isQuasicoherent E)
          (isQuasicoherentPieces_of_isQuasicoherent E') _
          (DCAG.ProjectiveBundle.baseChangeHom_toBase g E
            (isQuasicoherentPieces_of_isQuasicoherent E) E'
            (isQuasicoherentPieces_of_isQuasicoherent E') hE) ≫
        (symTwistBaseChangeIso g E E' hE).hom =
      DCAG.Chow.GenuineChern.twistQuotientTarget g
        (isQuasicoherentPieces_of_isQuasicoherent E') hE.inv :=
  DCAG.Chow.GenuineChern.twistQuotientPullback_comp_twistPullbackIso g _ _ hE.inv _ _ _

/-- The isomorphism `b^* 𝒪(1) ≅ 𝒪(1)` for the morphism `b : ℙ(ℰ') ⟶ ℙ(ℰ)`. -/
@[ega "II 4.1.3" "(1), special case"]
def tautologicalDatumTwistBaseChangeIso :
    (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).obj
        (tautologicalDatumTwist E) ≅ tautologicalDatumTwist E' :=
  (Scheme.Modules.pullbackComp (projectiveBundleBaseChange g E E' hE)
        (bundlePresentationIso E).inv).app
      (DCAG.ProjectiveBundleSplitting.tautologicalTwist E
        (isQuasicoherentPieces_of_isQuasicoherent E)) ≪≫
    (Scheme.Modules.pullbackCongr
        (projectiveBundleBaseChange_comp_bundlePresentationIso_inv g E E' hE)).app
      (DCAG.ProjectiveBundleSplitting.tautologicalTwist E
        (isQuasicoherentPieces_of_isQuasicoherent E)) ≪≫
    ((Scheme.Modules.pullbackComp (bundlePresentationIso E').inv
        (DCAG.ProjectiveBundle.baseChangeHom g E
          (isQuasicoherentPieces_of_isQuasicoherent E) E'
          (isQuasicoherentPieces_of_isQuasicoherent E') hE)).app
      (DCAG.ProjectiveBundleSplitting.tautologicalTwist E
        (isQuasicoherentPieces_of_isQuasicoherent E))).symm ≪≫
    (Scheme.Modules.pullback (bundlePresentationIso E').inv).mapIso
      (symTwistBaseChangeIso g E E' hE)

end DCAG.RelativeProj

end
