/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TautologicalBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ProjectiveBundleBaseChange
public import SchemeTheory.Divisors.ProjectiveBundle.Sections

/-!
# Base change of a tautological datum on a projective bundle

Let `g : X ⟶ Y` be a morphism of schemes, `E` a quasi-coherent module on `Y` and `E' ≅ g^*E`. Let `b
: 𝐏(E') ⟶ 𝐏(E)` be the base change morphism and `π`, `π'` the projections. The canonical isomorphism
`b^*π^*E ≅ π'^*E'` makes the pullback along `b` of a tautological datum on `𝐏(E)` one on `𝐏(E')`.

## Main definitions

* `DCAG.RelativeProj.tautologicalBaseChangeIso`: the isomorphism `b^*π^*E ≅ π'^*E'`.
* `DCAG.RelativeProj.TautologicalDatum.baseChange`: the base change of a tautological datum.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Y.Modules) [E.IsQuasicoherent]
  (E' : X.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The isomorphism `b^*π^*E ≅ π'^*E'`, for `b : 𝐏(E') ⟶ 𝐏(E)` the base change morphism. -/
def tautologicalBaseChangeIso :
    (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).obj
        ((Scheme.Modules.pullback (projectiveBundleToBase Y E)).obj E) ≅
      (Scheme.Modules.pullback (projectiveBundleToBase X E')).obj E' :=
  (Scheme.Modules.pullbackComp (projectiveBundleBaseChange g E E' hE)
      (projectiveBundleToBase Y E)).app E ≪≫
    (Scheme.Modules.pullbackCongr
      (projectiveBundleBaseChange_comp_projectiveBundleToBase g E E' hE)).app E ≪≫
    ((Scheme.Modules.pullbackComp (projectiveBundleToBase X E') g).app E).symm ≪≫
    (Scheme.Modules.pullback (projectiveBundleToBase X E')).mapIso hE.symm

/-- The morphism `b^*π^*E ⟶ π'^*E'` as the composite of the comparisons of iterated pullbacks and
`g^*E ≅ E'`. -/
@[reassoc] theorem tautologicalBaseChangeIso_hom :
    (tautologicalBaseChangeIso g E E' hE).hom =
      (Scheme.Modules.pullbackComp (projectiveBundleBaseChange g E E' hE)
          (projectiveBundleToBase Y E)).hom.app E ≫
        (Scheme.Modules.pullbackCongr
          (projectiveBundleBaseChange_comp_projectiveBundleToBase g E E' hE)).hom.app E ≫
        (Scheme.Modules.pullbackComp (projectiveBundleToBase X E') g).inv.app E ≫
        (Scheme.Modules.pullback (projectiveBundleToBase X E')).map hE.inv := by
  simp [tautologicalBaseChangeIso]

/-- The base change of a tautological datum on `𝐏(E)`: the pullback along `b` of its twist and of
its universal quotient. -/
def TautologicalDatum.baseChange (D : TautologicalDatum Y E) : TautologicalDatum X E' where
  twist := (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).obj D.twist
  invertible :=
    (@DCAG.Modules.isInvertible_pullback _ _ (projectiveBundleBaseChange g E E' hE) D.twist
        D.invertible)
  univ := (tautologicalBaseChangeIso g E E' hE).inv ≫
    (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).map D.univ
  epi_univ := by
    have := D.epi_univ
    infer_instance

/-- The twist of the base change is the pullback of the twist. -/
@[simp] theorem TautologicalDatum.baseChange_twist (D : TautologicalDatum Y E) :
    (D.baseChange g E E' hE).twist =
      (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).obj D.twist :=
  rfl

/-- The universal quotient of the base change is the pullback of the universal quotient, after the
inverse of `tautologicalBaseChangeIso`. -/
@[simp] theorem TautologicalDatum.baseChange_univ (D : TautologicalDatum Y E) :
    (D.baseChange g E E' hE).univ = (tautologicalBaseChangeIso g E E' hE).inv ≫
      (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).map D.univ :=
  rfl

end DCAG.RelativeProj

end
