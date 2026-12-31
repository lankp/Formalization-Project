/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/InvertibleObjectsFactorFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjects
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives

/-!
# An invertible module over a factor is flat over the structure sheaf of a ringed site

Let `(C, O)` be a ringed site with a locally finite direct product decomposition
`O = ∏_{n ∈ ℤ} O_n` of its structure sheaf
(`AlgebraicGeometry.RingedSite.InvertibleDerived.ProductDecomposition`) and let `H` be an
invertible `O_n`-module.  Then `H`, read as an `O`-module along the projection `O ⟶ O_n`, is flat
over `O`.

So the derived tensor product of two invertible `O_n`-modules, as `O`-modules, is their tensor
product (`DCAG.SheafOfModules.DerivedMonoidal.derivedTensorSingleIso`).

## Main results

* `...ProductDecomposition.isFlat_toOMod_of_isInvertibleModule`: **an invertible `O_n`-module
  read as an `O`-module is flat.**

The three dots abbreviate `AlgebraicGeometry.RingedSite.InvertibleDerived`.

## Implementation notes

An invertible `O_n`-module, read as an `O`-module, is a direct summand of a finite free `O`-module
on a covering of every object of the site (`...ProductDecomposition.summandSieve_mem`). A direct
summand of a finite free module is flat
(`DCAG.SheafOfModules.isFlat_of_isDirectSummandOfFiniteFree`), and flatness is local on the site
(`DCAG.SheafOfModules.isFlat_of_coversTop`).

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY) — the implication
  `(2) ⟹ (1)`, whose diagonal terms consume this flatness.
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N) — the local structure of
  an invertible module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.RingedSite.InvertibleDerived.ProductDecomposition

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The objects of the site over which a given `O`-module is a direct summand of a finite free
module, as a family indexed by itself. -/
def summandObject (D : ProductDecomposition X) (n : ℤ)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))) : Type u :=
  {W : X.C // IsDirectSummandOfFiniteFree ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)
    ((SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).obj
      ((D.toOMod n).obj L))}

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- **The objects over which an invertible factor module is a direct summand of a finite free
module cover the site.**  An invertible module is locally a direct summand of a finite free
module ([Stacks, Tag 0B8N]); here this is read at a factor. -/
theorem coversTop_summand (D : ProductDecomposition X) (n : ℤ)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    (hL : DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n) L) :
    X.J.CoversTop (fun W : D.summandObject n L => W.1) := by
  intro U
  refine X.J.superset_covering ?_ (summandSieve_mem D n L hL U)
  exact fun W g hg => ⟨⟨W, hg⟩, ⟨𝟙 W⟩⟩

/-- **An invertible module over a factor of a product decomposition, read as a module over the
structure sheaf, is flat.**  It is a direct summand of a finite free `O`-module over
each member of a covering of every object of the site; a direct summand of a finite free module is
flat (`DCAG.SheafOfModules.isFlat_of_isDirectSummandOfFiniteFree`, read at the localized ringed
site); and flatness is local on the site (`DCAG.SheafOfModules.isFlat_of_coversTop`). -/
theorem isFlat_toOMod_of_isInvertibleModule (D : ProductDecomposition X) (n : ℤ)
    (H : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    (hH : DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n) H) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.O)
      ((D.toOMod n).obj H) :=
  DCAG.SheafOfModules.isFlat_of_coversTop (D.coversTop_summand n H hH) _ fun W =>
    DCAG.SheafOfModules.isFlat_of_isDirectSummandOfFiniteFree (Y := X.over W.1) _ W.2

end AlgebraicGeometry.RingedSite.InvertibleDerived.ProductDecomposition

end
