/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraSheafFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Constructions.DirectSumQuasiCompactSections
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationUnitSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace
public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.Proper
public import SchemeTheory.Divisors.ReesAlgebraModule
public import SchemeTheory.Divisors.ReesAlgebraTotalModule
public import SchemeTheory.Divisors.ReesSituationComparison
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebra.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Rees algebra of an ideal sheaf of finite type

Let `ℐ` be an ideal sheaf of finite type on a scheme `X`. The Rees algebra `⨁ₙ ℐⁿ` is a sheaf of
algebras of finite type. Over an affine open `U`, its ring of sections is the Rees algebra of the
ideal `ℐ(U)`.

## Main definitions

* `DCAG.RelativeProj.Situation.sectionRingTotalEquiv`: the ring of sections of a graded algebra, as
  a sum over the integers.
* `DCAG.Blowup.reesSectionsRingEquiv`: the ring of sections of the Rees algebra.

## Main results

* `DCAG.Blowup.reesSectionsRingEquiv_algebraMap`
* `DCAG.Blowup.isFiniteType_reesAlgebraSheaf`

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 01T6](https://stacks.math.columbia.edu/tag/01T6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u}) (U : s.base.Opens)

/-- The inclusion of the sections of degree `n` in the sum over the integers. -/
def inclTotal (n : ℕ) :
    s.sectionPieces U n →+ s.algebra.toPresheafGradedAlgebra.Total (op U) where
  toFun x := s.algebra.toPresheafGradedAlgebra.incl (n : ℤ) x
  map_zero' := s.algebra.toPresheafGradedAlgebra.incl_zero (n : ℤ)
  map_add' := s.algebra.toPresheafGradedAlgebra.incl_add (n : ℤ)

/-- The homomorphism from the sum of the sections of degree `n ≥ 0` to the sum over the integers. -/
def sectionRingToTotal :
    s.sectionRing U →+* s.algebra.toPresheafGradedAlgebra.Total (op U) :=
  DirectSum.toSemiring (inclTotal s U)
    (by
      change s.algebra.toPresheafGradedAlgebra.incl 0
        (GradedMonoid.GOne.one : s.sectionPieces U 0) = 1
      rw [gradedOne_eq_algebraOne s U]
      exact (s.algebra.toPresheafGradedAlgebra.one_eq_incl (op U)).symm)
    (fun {n p} a b ↦ by
      change s.algebra.toPresheafGradedAlgebra.incl ((n + p : ℕ) : ℤ)
          (GradedMonoid.GMul.mul a b) =
        s.algebra.toPresheafGradedAlgebra.incl (n : ℤ) a *
          s.algebra.toPresheafGradedAlgebra.incl (p : ℤ) b
      rw [gradedMul_eq_algebraMul s U n p a b]
      exact (s.algebra.toPresheafGradedAlgebra.incl_mul_incl (n : ℤ) (p : ℤ) a b).symm)

/-- The homomorphism `sectionRingToTotal` on a section of degree `n` is the inclusion. -/
theorem sectionRingToTotal_of (n : ℕ) (a : s.sectionPieces U n) :
    sectionRingToTotal s U (DirectSum.of (s.sectionPieces U) n a) =
      s.algebra.toPresheafGradedAlgebra.incl (n : ℤ) a :=
  DirectSum.toSemiring_of (inclTotal s U) _ _ n a

/-- The homomorphism `sectionRingToTotal` is the inclusion of the sum over the natural numbers in
that over the integers. -/
theorem sectionRingToTotal_eq (z : s.sectionRing U) :
    sectionRingToTotal s U z =
      DCAG.directSumNatToIntApp (fun i : ℤ ↦ (s.algebra.piece i).val) (op U) z := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | of n a =>
      rw [sectionRingToTotal_of,
        DCAG.directSumNatToIntApp_of (fun i : ℤ ↦ (s.algebra.piece i).val) (op U) n a]
      rfl
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']; rfl

/-- The homomorphism `sectionRingToTotal` is bijective, since the parts of negative degree are zero.
-/
theorem bijective_sectionRingToTotal : Function.Bijective (sectionRingToTotal s U) :=
  (funext (sectionRingToTotal_eq s U)) ▸
    DCAG.bijective_directSumNatToIntApp (fun i : ℤ ↦ (s.algebra.piece i).val) (op U)
      fun n hn ↦ DCAG.subsingleton_of_isZero (s.negative_isZero n hn) (op U)

/-- The isomorphism of the sum of the sections of degree `n ≥ 0` with the sum over the integers. -/
def sectionRingTotalEquiv :
    s.sectionRing U ≃+* s.algebra.toPresheafGradedAlgebra.Total (op U) :=
  RingEquiv.ofBijective (sectionRingToTotal s U) (bijective_sectionRingToTotal s U)

/-- The isomorphism `sectionRingTotalEquiv` is compatible with the maps from the structure sheaf. -/
theorem sectionRingTotalEquiv_baseMap (r : s.base.ringCatSheaf.obj.obj (op U)) :
    sectionRingTotalEquiv s U (s.sectionRingBaseMap U r) =
      s.algebra.toPresheafGradedAlgebra.structureMap (op U) r := by
  change sectionRingToTotal s U (s.sectionRingBaseMap U r) = _
  rw [sectionRingBaseMap_eq_of_smul_one s U r,
    sectionRingToTotal_of s U 0 (r • s.algebra.one.eval (op U))]
  exact (s.algebra.toPresheafGradedAlgebra.incl_smul _ r _).trans
    (congrArg (fun z ↦ r • z)
      (s.algebra.toPresheafGradedAlgebra.one_eq_incl (op U)).symm)

end DCAG.RelativeProj.Situation

open DCAG.RelativeProj DCAG.RelativeSpec

namespace DCAG.Blowup

/-- The isomorphism `reesSectionRingEquiv` is one of algebras over the functions on `U`. -/
theorem reesSectionRingEquiv_baseMap {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (r : X.ringCatSheaf.obj.obj (op U.1)) :
    AlgebraicGeometry.reesSectionRingEquiv J U
        ((AlgebraicGeometry.reesSituation J).sectionRingBaseMap U.1 r) =
      algebraMap Γ(X, U.1) ↥(reesAlgebra (J.ideal U)) r :=
  Subtype.ext (AlgebraicGeometry.coe_reesSectionGradedHom_baseMap J U r)

/-- Over an affine open `U`, the ring of sections of a model of the Rees algebra of `J` is the Rees
algebra of `J(U)`. -/
def ReesModel.totalSectionsEquiv {s : Situation.{u}} {J : s.base.IdealSheafData}
    (m : ReesModel s J) (U : s.base.affineOpens) :
    ↥(reesAlgebra (J.ideal U)) ≃+*
      ((s.algebra.toPresheafGradedAlgebra.totalSheaf
        (Opens.grothendieckTopology (s.base : TopCat))).obj.obj (op U.1)) :=
  (AlgebraicGeometry.reesSectionRingEquiv J U).symm.trans
    ((m.sectionRingEquiv U).symm.trans
      ((Situation.sectionRingTotalEquiv s U.1).trans
        (DCAG.RelativeSpec.totalSectionsRingEquiv s.base s.algebra s.mul_comm U.2)))

/-- The isomorphism `totalSectionsEquiv` is one of algebras over the functions on `U`. -/
theorem ReesModel.totalSectionsEquiv_algebraMap {s : Situation.{u}}
    {J : s.base.IdealSheafData} (m : ReesModel s J) (U : s.base.affineOpens)
    (r : Γ(s.base, U.1)) :
    m.totalSectionsEquiv U (algebraMap Γ(s.base, U.1) ↥(reesAlgebra (J.ideal U)) r) =
      s.algebra.toPresheafGradedAlgebra.totalUnit
        (Opens.grothendieckTopology (s.base : TopCat)) (op U.1)
        (s.algebra.toPresheafGradedAlgebra.structureMap (op U.1) r) := by
  have h1 : (AlgebraicGeometry.reesSectionRingEquiv J U).symm
      (algebraMap Γ(s.base, U.1) ↥(reesAlgebra (J.ideal U)) r) =
      (AlgebraicGeometry.reesSituation J).sectionRingBaseMap U.1 r := by
    rw [← reesSectionRingEquiv_baseMap J U r, RingEquiv.symm_apply_apply]
  have h2 : (m.sectionRingEquiv U).symm
      ((AlgebraicGeometry.reesSituation J).sectionRingBaseMap U.1 r) =
      s.sectionRingBaseMap U.1 r := by
    rw [← m.sectionHom_sectionRingBaseMap U r]
    exact (m.sectionRingEquiv U).symm_apply_apply _
  exact congrArg (DCAG.RelativeSpec.totalSectionsRingEquiv s.base s.algebra s.mul_comm U.2)
    ((congrArg (Situation.sectionRingTotalEquiv s U.1)
      ((congrArg (m.sectionRingEquiv U).symm h1).trans h2)).trans
        (Situation.sectionRingTotalEquiv_baseMap s U.1 r))

/-- Over an affine open `U`, the ring of sections of the Rees algebra of `J` is the Rees algebra of
`J(U)`. -/
def reesSectionsRingEquiv {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.affineOpens) :
    ↥(reesAlgebra (J.ideal U)) ≃+* AlgebraSheaf.sections (reesAlgebraSheaf J) U.1 :=
  (reesSituationModel J).totalSectionsEquiv U

/-- The isomorphism `reesSectionsRingEquiv` is one of algebras over the functions on `U`. -/
theorem reesSectionsRingEquiv_algebraMap {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (r : Γ(X, U.1)) :
    reesSectionsRingEquiv J U (algebraMap Γ(X, U.1) ↥(reesAlgebra (J.ideal U)) r) =
      ((reesAlgebraSheaf J).hom.hom.app (op U.1)).hom r :=
  (reesSituationModel J).totalSectionsEquiv_algebraMap U r

/-- The Rees algebra of an ideal sheaf of finite type is of finite type. -/
theorem isFiniteType_reesAlgebraSheaf {X : Scheme.{u}} (J : X.IdealSheafData)
    (hfg : ∀ U : X.affineOpens, (J.ideal U).FG) :
    AlgebraSheaf.IsFiniteType (reesAlgebraSheaf J) := by
  intro U hU
  have halg : RingHom.FiniteType
      (algebraMap Γ(X, U) ↥(reesAlgebra (J.ideal ⟨U, hU⟩))) :=
    RingHom.finiteType_algebraMap.2 (finiteType_reesAlgebra_of_fg _ (hfg ⟨U, hU⟩))
  have htr := RingHom.finiteType_respectsIso.1 _ (reesSectionsRingEquiv J ⟨U, hU⟩) halg
  refine (show (reesSectionsRingEquiv J ⟨U, hU⟩).toRingHom.comp
    (algebraMap Γ(X, U) ↥(reesAlgebra (J.ideal ⟨U, hU⟩))) =
      ((reesAlgebraSheaf J).hom.hom.app (op U)).hom from ?_) ▸ htr
  exact RingHom.ext fun r ↦ reesSectionsRingEquiv_algebraMap J ⟨U, hU⟩ r

/-- The Rees algebra of an ideal sheaf on a locally Noetherian scheme is of finite type. -/
@[ega "IV 19.4.10" "more general"]
theorem isFiniteType_reesAlgebraSheaf_of_isLocallyNoetherian {X : Scheme.{u}}
    [IsLocallyNoetherian X] (J : X.IdealSheafData) :
    AlgebraSheaf.IsFiniteType (reesAlgebraSheaf J) :=
  isFiniteType_reesAlgebraSheaf J fun U ↦
    have := IsLocallyNoetherian.component_noetherian (X := X) U
    IsNoetherian.noetherian (J.ideal U)

end DCAG.Blowup

end
