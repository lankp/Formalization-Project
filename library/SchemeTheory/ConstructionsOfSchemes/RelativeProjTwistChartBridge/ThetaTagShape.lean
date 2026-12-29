/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwistChartBridge/ThetaTagShape.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineBaseHom
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeronese
public import SchemeTheory.ConstructionsOfSchemes.MorphismsIntoProj
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOneRepresents
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartDegreeOpenEquiv
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.DegreeOpenCover
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerInteger
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import Mathlib.CategoryTheory.Category.Basic
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Integer
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import SchemeTheory.MorphismsOfSchemes.ChartImmersionFinish.Basic
public import SchemeTheory.MorphismsOfSchemes.Conormal.ConormalSequenceMiddle
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.RelevantCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartRatioPullback
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistPowers.Clause
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineFdRepresentable
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjInvertibleMorphism.ClauseTwoRepresenting

/-!
# The morphism `r_{d, ℒ, ψ}` of Lemma 01O1 over an arbitrary base

[Stacks, Tag 01O1] opens by naming two things about its morphism: it is *attached to the
quadruple* `(f : T → S, d, ℒ, ψ)`, and it is an *`S`-morphism* `T ⟶ Proj_S(𝒜)`. Its proof names a
third: the morphism lands in the degree-`d` locus `U_d` of Equation 27.12.0.1, because the
quadruple defines an element of `F_d(T)` and `U_d` represents `F_d`.

Before this file the repository had those clauses only in weakened form.
`...RelativeProjTwistChartBridge.classifyingHom_topChart_comp_toBase` proves the over-`S` identity
for a base that is **affine**, and
`...RelativeProjQcohSheaf.RepresentingProjData.associatedMorphism_comp_toBase` proves it for a
morphism defined from a **carried** `RepresentingProjData`.

**Neither restriction is needed.** `...RelativeProjQcohSheaf.Fd.homDegreeOpen` of
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartDegreeOpenEquiv` attaches to a class
in
`F_d(T)` a morphism into the relative `U_d` of an arbitrary relative homogeneous spectrum over an
arbitrary base, and `...Fd.homDegreeOpen_comp_toBase` says it lies over the morphism the class
records. Composing with the inclusion `U_d ⊆ Proj_S(𝒜)` gives the tag's morphism with both
clauses, under Situation 01NN and `d ≥ 1` alone.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjTwistChartBridge.thetaMorphism`: **the morphism
  `r_{d, ℒ, ψ} : T ⟶ Proj_S(𝒜)` of [Stacks, Tag 01O1]**, over an arbitrary base.

## Main results

* `...RelativeProjTwistChartBridge.thetaMorphism_eq_homEquiv_symm`: **it is the morphism the
  representability of `F` attaches to the class of the quadruple**, through the representation of
  [Stacks, Tag 01NZ].
* `...RelativeProjTwistChartBridge.thetaMorphism_comp_toBase`: **it is a morphism over `S`.**

## What this file does not do

**It does not produce `θ`.** The results above are the structural half of the tag; the
`θ`-assertion needs the commutativity of the characterising triangle. The sibling module
`ThetaTriangle` of this directory states the equation and records why neither an induction on the
degree nor its degree-one instance alone reaches it; the whole tag is
`...RelativeProjTwistChartBridge.tag01O1` of
`StacksFrontier.AlgebraicGeometry.RelativeProjTwistChartBridge.ThetaIsomorphism`.

## References

* [Stacks Project, Tag 01O1](https://stacks.math.columbia.edu/tag/01O1)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
open DCAG.AlgebraicGeometry.RelativeProjTwists
universe u

namespace DCAG.AlgebraicGeometry.RelativeProjTwistChartBridge

variable {S T : Scheme.{u}} {A : SheafGradedAlgebra.{u} S} {d : ℕ} {f : T ⟶ S}

/-! ### The morphism the tag attaches to a quadruple -/

/-- **The morphism `r_{d, ℒ, ψ} : T ⟶ Proj_S(𝒜)` of [Stacks, Tag 01O1]**, over an arbitrary base:
the morphism into the relative degree-`d` locus `U_d` that the representation of `F_d` attaches to
the class of the quadruple, followed by the inclusion `U_d ⊆ Proj_S(𝒜)`.

This is the source's own description — *"the quadruple defines an element of `F_d(T)`; let
`U_d ⊆ Proj_S(𝒜)` be the locus where `𝒪(d)` is invertible; `U_d` represents `F_d`"* — with
`...RelativeProjQcohSheaf.Fd.homDegreeOpen` supplying the representation over an arbitrary base.

It **is** the morphism that the representability of `F` gives: by
`...RelativeProjTwistChartBridge.thetaMorphism_eq_homEquiv_symm` it is the image of the class of
the quadruple under the representation
`...RelativeProjQcohSheaf.relativeProjRepresentableByFunctorUnconditional` of the functor `F` of
the display 01NX by `Proj_S(𝒜)`, which is the representation registered for [Stacks, Tag 01NZ]
and [Stacks, Tag 01NY]. (`...RelativeProjQcohSheaf.RepresentingProjData.associatedMorphism` is the
same construction relative to a representation carried as a hypothesis bundle; the representation
used here is the one the repository proves.) -/
def thetaMorphism (hd : 0 < d) (P : Quadruple f (situationAlgebra A) (d : ℤ)) :
    T ⟶ (relativeProj A).scheme :=
  Fd.homDegreeOpen A (relativeProj A) hd (Fd.mk f P) ≫
    ((relativeProj A).degreeOpen d).ι

/-- **The canonical isomorphism of [Stacks, Tag 01NZ] from `Proj_S(𝒜)` to itself is the
identity**: the identity is compatible with the charts and lies over `S`, and the isomorphism with
those two properties is unique. -/
theorem canonicalIso_relativeProj_eq_refl :
    canonicalIso A (relativeProj A) = Iso.refl (relativeProj A).scheme :=
  (existsUnique_isoOver A (relativeProj A)).unique
    ⟨fun U => chart_comp_canonicalIso_hom A (relativeProj A) U,
      canonicalIso_hom_comp_toBase A (relativeProj A)⟩
    ⟨fun _ => Category.comp_id _, Category.id_comp _⟩

/-- **`r_{d, ℒ, ψ}` is the morphism the representability of `F` gives.** The morphism of
`thetaMorphism` is the image of the class of the quadruple in `F(T)` under the representation
`...RelativeProjQcohSheaf.relativeProjRepresentableByFunctorUnconditional` of the functor `F` of
the display 01NX by `Proj_S(𝒜)` — the representation of [Stacks, Tag 01NZ], i.e. the `S`-morphism
the source calls *associated* to the quadruple.

The representation sends that class to the morphism into `U_d` followed by `U_d ⊆ Proj_S(𝒜)` and
by the canonical isomorphism `Proj_S(𝒜) ≅ Proj_S(𝒜)` (`...F.classifyingMorphism_mk`), and that
isomorphism is the identity (`canonicalIso_relativeProj_eq_refl`). -/
theorem thetaMorphism_eq_homEquiv_symm (hd : 0 < d)
    (P : Quadruple f (situationAlgebra A) (d : ℤ)) :
    thetaMorphism hd P =
      (relativeProjRepresentableByFunctor A).homEquiv.symm
        (RelativeProjInvertibleMorphism.F.toLim A (F.mk f (by exact_mod_cast hd) P)) := by
  refine Eq.trans ?_ (RelativeProjInvertibleMorphism.F.classifyingMorphism_mk A hd P).symm
  rw [canonicalIso_relativeProj_eq_refl, Iso.refl_inv, Category.comp_id]
  rfl

/-- **[Stacks, Tag 01O1]: the morphism attached to a quadruple is a morphism over `S`**, over an
arbitrary base. Composed with the structure morphism of `Proj_S(𝒜)` it is the quadruple's own `f`.

This is `...RelativeProjQcohSheaf.Fd.homDegreeOpen_comp_toBase` read through the associativity of
composition. Nothing is assumed beyond Situation 01NN and `d ≥ 1`: in particular the base is not
required to be affine, as in
`...RelativeProjTwistChartBridge.classifyingHom_topChart_comp_toBase`, and no
`RepresentingProjData` is carried, as in
`...RelativeProjQcohSheaf.RepresentingProjData.associatedMorphism_comp_toBase`. -/
theorem thetaMorphism_comp_toBase (hd : 0 < d) (P : Quadruple f (situationAlgebra A) (d : ℤ)) :
    thetaMorphism hd P ≫ (relativeProj A).toBase = f := by
  rw [thetaMorphism, Category.assoc]
  exact Fd.homDegreeOpen_comp_toBase A (relativeProj A) hd (Fd.mk f P)

end DCAG.AlgebraicGeometry.RelativeProjTwistChartBridge

end
