/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineClassifyingRoundTrip.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjFunctorSurjective
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleMorphismConverse
public import SchemeTheory.ConstructionsOfSchemes.OrderedOpenCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineQuadrupleRoundTrip

/-!
# The class of a morphism to `U_d` determines the morphism

Let `S` be affine, `𝒜` a graded `𝒪_S`-algebra with quasi-coherent pieces, `A` its graded ring of
global sections and `U_d` the union of the opens `D₊(f)` of `Proj A` with `f` of degree `d`. The
open `U_d` represents the functor `F_d` ([Stacks, Tag 01NU]): `F_d(T)` is the set of the quadruples
`(d, f, L, ψ)`, with `f : T ⟶ S`, an invertible module `L` on `T` and a graded map `ψ` from
`f^*𝒜^{(d)}` to the tensor powers of `L`, surjective in degree one, up to strict equivalence. A
morphism `φ : T ⟶ U_d` gives a class in `F_d(T)` by the pullback of the universal family, and a
class gives a classifying morphism. The classifying morphism of the class of `φ` is `φ`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.classifyingHom_quadrupleOfHom`: the
  statement for quadruples.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.classifyingHomOfClass_fdOfHom`: the
  statement for classes.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (psiSection)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open DCAG.AlgebraicGeometry.ProjDegreeOpenUniversalTriple (universalVeroneseSections
  iSup_nonvanishingOpen_psiSection_universalVeroneseSections_eq_top)
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {T S : Scheme.{u}} {B : SheafGradedAlgebra S} {k : ℕ}

/-- Equal graded maps have the same classifying morphism. -/
private theorem classifyingHom_congr {Y : Scheme.{u}} {N : Y.Modules}
    [DCAG.Ample.IsInvertibleModule Y N]
    (hk : 0 < k) {χ χ' : VeroneseSections (B.grading (⊤ : S.Opens)) k N} (h : χ = χ')
    (hg : ⨆ g : B.grading (⊤ : S.Opens) k,
      nonvanishingOpen Y N (psiSection (B.grading (⊤ : S.Opens)) χ g) = ⊤)
    (hg' : ⨆ g : B.grading (⊤ : S.Opens) k,
      nonvanishingOpen Y N (psiSection (B.grading (⊤ : S.Opens)) χ' g) = ⊤) :
    DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom
          (B.grading (⊤ : S.Opens)) hk χ hg
      = DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom
          (B.grading (⊤ : S.Opens)) hk χ' hg' := by
  subst h
  rfl

/-- The classifying morphism of the quadruple given by a morphism `φ : T ⟶ U_d` is `φ`. -/
theorem Quadruple.classifyingHom_quadrupleOfHom [IsAffine S] (hk : 0 < k)
    (hqc : ∀ n : ℤ, ((situationAlgebra B).piece n).IsQuasicoherent)
    (φ : T ⟶ (degreeOpen (B.grading (⊤ : S.Opens)) k).toScheme) :
    Quadruple.classifyingHom hk hqc (AffineTripleSections.quadrupleOfHom B φ hk) = φ := by
  refine Eq.trans (classifyingHom_congr hk
      (AffineTripleSections.veroneseSections_twisting B
        (AffineTripleSections.pullbackUniversalSections B φ)
        (AffineTripleSections.iSup_nonvanishingOpen_pullbackUniversalSections B φ) hk)
      (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top hqc
        (AffineTripleSections.quadrupleOfHom B φ hk))
      (AffineTripleSections.iSup_nonvanishingOpen_pullbackUniversalSections B φ)) ?_
  refine Eq.trans (ProjClassifyingPullback.classifyingHom_pullbackSections
      (B.grading (⊤ : S.Opens)) hk (universalVeroneseSections (B.grading (⊤ : S.Opens)) k)
      (iSup_nonvanishingOpen_psiSection_universalVeroneseSections_eq_top
        (B.grading (⊤ : S.Opens)) k) φ) ?_
  rw [ProjClassifyingPullback.classifyingHom_universalVeroneseSections
      (B.grading (⊤ : S.Opens)) k hk, Category.comp_id]

/-- The classifying morphism of the class in `F_d(T)` given by a morphism `φ : T ⟶ U_d` is `φ`. -/
theorem Quadruple.classifyingHomOfClass_fdOfHom [IsAffine S] (hk : 0 < k)
    (hqc : ∀ n : ℤ, ((situationAlgebra B).piece n).IsQuasicoherent)
    (φ : T ⟶ (degreeOpen (B.grading (⊤ : S.Opens)) k).toScheme) :
    Quadruple.classifyingHomOfClass hk hqc (AffineTripleSections.fdOfHom B φ hk).2 = φ :=
  Quadruple.classifyingHom_quadrupleOfHom hk hqc φ

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
