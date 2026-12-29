/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/SectionsEquivBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ProjectiveBundle.ClassifiesDescent.Descent
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.ClassifiesDescent.SectionChain
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.ClassifiesDescent.ExistsClassifies
public import SchemeTheory.Divisors.ProjectiveBundle.ClassifiesDescent.Uniqueness
public import SchemeTheory.Divisors.ProjectiveBundle.SectionsBaseChange
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChangeSpec
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The bijection between sections of `𝐏(ℰ) ⟶ X` and invertible quotients commutes with base change

Let `g : X ⟶ Y` be a morphism of schemes and `E` a quasi-coherent `𝒪_Y`-module. Tag 0B3V's
bijection `DCAG.RelativeProj.projectiveBundleSectionsEquiv` exists on both sides: between the
sections of `𝐏(E) ⟶ Y` and the invertible quotients of `E`, and between the sections of
`𝐏(g^*E) ⟶ X` and the invertible quotients of `g^*E`. This file proves that the two bijections
form a commuting square with the two base-change maps: `DCAG.RelativeProj.sectionBaseChange` on
sections and `DCAG.ProjectiveBundleQuotients.baseChangeClass` on classes of quotients.

## Main results

* `DCAG.RelativeProj.TautologicalDatum.sectionsMap_eq_of_univ_comp`: two tautological data
  whose universal quotients agree up to an isomorphism of twists have the same `sectionsMap`.

## Implementation notes

`DCAG.RelativeProj.sectionsMap_sectionBaseChange` proves the square for an arbitrary datum `D`
on `𝐏(E)` and the *base-changed* datum `D.baseChange` on `𝐏(g^*E)`. The canonical datum
`DCAG.RelativeProj.tautologicalDatum` of `𝐏(g^*E)` is not that datum on the nose, but its
universal quotient is the base-changed one followed by
`DCAG.RelativeProj.tautologicalDatumTwistBaseChangeIso`
(`RelativeProj.tautologicalDatum_baseChange_univ_comp_tautologicalDatumTwistBaseChangeIso_hom`), so
the two data classify the same quotients.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

namespace TautologicalDatum

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

/-- **Two tautological data with the same universal quotient classify the same quotients**: if
the universal quotient of `D` followed by an isomorphism of twists is that of `D'`, the maps from
sections to classes of invertible quotients agree. -/
theorem sectionsMap_eq_of_univ_comp (D D' : TautologicalDatum X F) (φ : D.twist ≅ D'.twist)
    (h : D.univ ≫ φ.hom = D'.univ) : D.sectionsMap = D'.sectionsMap := by
  funext σ
  refine Quotient.sound ⟨(Scheme.Modules.pullback σ.1).mapIso φ, ?_⟩
  change (D.pullbackQuotientMap σ.1 σ.2) ≫ (Scheme.Modules.pullback σ.1).map φ.hom =
    D'.pullbackQuotientMap σ.1 σ.2
  simp only [pullbackQuotientMap, Category.assoc, ← Functor.map_comp, h]

end TautologicalDatum

end DCAG.RelativeProj

end
