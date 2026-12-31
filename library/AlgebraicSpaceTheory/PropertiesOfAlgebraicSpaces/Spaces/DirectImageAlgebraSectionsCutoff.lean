/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageAlgebraSectionsCutoff.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FreeModuleQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SectionsCardinality

/-!
# The size of the sections of a direct image algebra

## Main results

* `AlgebraicGeometry.Space.mk_sections_smallEtaleDirectImage_lt_of_forall`: a bound on the sections
  of a sheaf over the étale charts holds for its direct image.
* `AlgebraicGeometry.Space.sectionsBelowCutoff_pushforwardAlgebra`: a direct image algebra has fewer
  sections over an étale chart than the bound of the site.

## References

* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let $f \colon X \to Y$ be a morphism of algebraic spaces and $P$ a sheaf of sets on $X$ with
fewer than $\kappa$ sections over each étale chart. Then $f_*P$ has fewer than $\kappa$ sections
over each étale chart. -/
theorem mk_sections_smallEtaleDirectImage_lt_of_forall {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) {κ : Cardinal.{u}}
    (hP : ∀ W : SmallEtale B S hS X.1, #(P.obj.obj (op W)) < κ)
    (V : SmallEtale B S hS Y.1) :
    #(((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V)) < κ := by
  obtain ⟨W, W', a, b, ⟨e⟩⟩ :=
    exists_smallEtaleDirectImageChartEqualizerEquiv B S hS f P V
  exact ((mk_congr e).trans_le (mk_subtype_le _)).trans_lt (hP W)

/-- For a morphism $f \colon Y \to X$ of algebraic spaces, $f_*\mathcal O_Y$ has fewer sections over
each étale chart than the cardinal bound of the site. -/
theorem sectionsBelowCutoff_pushforwardAlgebra {X : AlgebraicSpaces B S hS} (Y : Over X) :
    AlgebraSheaf.SectionsBelowCutoff B S hS (pushforwardAlgebra B S hS Y) := fun V ↦ by
  change #(((smallEtaleDirectImage B S hS Y.hom).obj
    ((smallEtaleRingedTopos B S hS Y.left).forgetRing.obj
      (smallEtaleRingedTopos B S hS Y.left).O)).obj.obj (op V)) < B.cutoff
  exact mk_sections_smallEtaleDirectImage_lt_of_forall B S hS Y.hom _
    (fun W ↦ mk_sections_lt_cutoff B W.obj.left.left.property ⊤) V

end AlgebraicGeometry.Space
