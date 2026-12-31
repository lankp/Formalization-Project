/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/GluedRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import SchemeTheory.ConstructionsOfSchemes.Descent.RelativeGluingOverBasis
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection

/-!
# Uniqueness of the relative `Proj` of a graded algebra

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`.  A scheme over `S` with the
charts `Proj 𝒜(U)`, for the affine opens `U` of `S`, is isomorphic over `S` to the relative `Proj`
of `𝒜`, by a unique isomorphism compatible with the charts.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.situationAlgebra`: a `SheafGradedAlgebra`, as a
  `SheafOfModules.GradedAlgebra`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.canonicalIso`: the isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.existsUnique_isoOver`: existence and uniqueness.

## References

* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01O1](https://stacks.math.columbia.edu/tag/01O1)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue

universe u w

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- A quasi-coherent graded algebra on `S`, as a sheaf of `ℤ`-graded algebras. -/
def situationAlgebra :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace) where
  piece := A.piece
  mul i j :=
    { app := fun U ↦ (A.mul i j).app U.unop
      map_smul_left := fun U r x y ↦ (A.mul i j).map_smul_left U.unop r x y
      map_smul_right := fun U r x y ↦ (A.mul i j).map_smul_right U.unop r x y
      naturality := fun {_U _V} f x y ↦ (A.mul i j).naturality (leOfHom f.unop) x y }
  one := PresheafOfModules.sectionsMk (fun U ↦ A.one U.unop)
    (fun {_U _V} f ↦ A.one_res (leOfHom f.unop))
  mul_assoc i j k U a b c := A.mul_assoc i j k U.unop a b c
  one_mul i U a := A.one_mul i U.unop a
  mul_one i U a := A.mul_one i U.unop a

/-- The charts `Proj 𝒜(U)` for the affine opens `U` of `S`, as glueing data over `S`. -/
def affineProjGluingData : Scheme.BasisGluingData S S.affineOpens where
  obj U := AlgebraicGeometry.Proj (A.grading U.1)
  proj U := projInclusionToOpen A U.1 U.2
  res := fun {V U} h ↦ projInclusionMap A V.1 U.1 h V.2 U.2
  isPullback_res := fun {V U} h ↦ projInclusion_isPullback A V.1 U.1 h V.2 U.2
  res_trans := fun {W V U} hWV hVU ↦
    (projInclusionMap_comp A W.1 V.1 U.1 hWV hVU W.2 V.2 U.2).symm

/-- A scheme over `S` with the charts `Proj 𝒜(U)`, as a solution of the glueing problem
`affineProjGluingData`. -/
def gluingOfProjData (P : RelativeProjData A) : (affineProjGluingData A).Gluing where
  base := P.scheme
  toBase := P.toBase
  chart U := P.chart U.1 U.2
  isPullback_chart U := (P.chart_isPullback U.1 U.2).flip
  res_comp_chart := fun {V U} h ↦ P.chart_transition V.1 U.1 h V.2 U.2

/-- The isomorphism of the relative `Proj` with a scheme over `S` with the same charts. -/
def canonicalIso (P : RelativeProjData A) : (relativeProj A).scheme ≅ P.scheme :=
  (gluingOfProjData A (relativeProj A)).isoOfGluing S.isBasis_affineOpens (gluingOfProjData A P)

/-- The isomorphism `canonicalIso A P` is compatible with the charts. -/
@[simp]
theorem chart_comp_canonicalIso_hom (P : RelativeProjData A) (U : S.affineOpens) :
    (relativeProj A).chart U.1 U.2 ≫ (canonicalIso A P).hom = P.chart U.1 U.2 :=
  (gluingOfProjData A (relativeProj A)).chart_comp_desc S.isBasis_affineOpens
    (gluingOfProjData A P) U

/-- The isomorphism `canonicalIso A P` is one over `S`. -/
@[simp]
theorem canonicalIso_hom_comp_toBase (P : RelativeProjData A) :
    (canonicalIso A P).hom ≫ P.toBase = (relativeProj A).toBase :=
  (gluingOfProjData A (relativeProj A)).desc_comp_toBase S.isBasis_affineOpens
    (gluingOfProjData A P)

/-- There is exactly one isomorphism over `S` compatible with the charts from the relative `Proj` to
a scheme over `S` with the same charts. -/
theorem existsUnique_isoOver (P : RelativeProjData A) :
    ∃! e : (relativeProj A).scheme ≅ P.scheme,
      (∀ U : S.affineOpens, (relativeProj A).chart U.1 U.2 ≫ e.hom = P.chart U.1 U.2) ∧
        e.hom ≫ P.toBase = (relativeProj A).toBase :=
  (gluingOfProjData A (relativeProj A)).existsUnique_isoOfGluing S.isBasis_affineOpens
    (gluingOfProjData A P)

/-- The representations of a functor by the relative `Proj` correspond to those by a scheme over `S`
with the same charts. -/
def representableByEquiv (P : RelativeProjData A) (G : Scheme.{u}ᵒᵖ ⥤ Type w) :
    G.RepresentableBy P.scheme ≃ G.RepresentableBy (relativeProj A).scheme :=
  Functor.RepresentableBy.equivOfIsoObj (canonicalIso A P)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
