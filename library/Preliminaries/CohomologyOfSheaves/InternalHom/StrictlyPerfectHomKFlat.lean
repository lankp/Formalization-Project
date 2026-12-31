/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StrictlyPerfectHomKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.PresheafTensorAdditive
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeStrictlyPerfect
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat

/-!
# The internal Hom complex out of a strictly perfect complex is K-flat

Let `E` and `F` be complexes of modules on a ringed space, with `E` strictly perfect and `F` K-flat.
Then `SheafHom(E, F)` is K-flat. For an acyclic complex `G`, the morphism
`Tot(G ⊗ SheafHom(E, F)) ⟶ SheafHom(E, Tot(G ⊗ F))` is a quasi-isomorphism to an acyclic complex.

## Main results

* `DCAG.SheafOfModules.isKFlat_sheafHomComplex_of_isKFlat`: the statement above.

## References

* [Stacks Project, Tag 0GM5](https://stacks.math.columbia.edu/tag/0GM5)
* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 0BYT](https://stacks.math.columbia.edu/tag/0BYT)
* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
* [Stacks Project, Tag 06Y9](https://stacks.math.columbia.edu/tag/06Y9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace ZeroObject

namespace DCAG.SheafOfModules

universe u

section Zero

variable (Y : RingedSite.{u, u, u})

/-- The internal Hom sheaf into a zero module is zero: a morphism into a zero object is the
zero morphism, so the sheaf of such morphisms has only the zero section. -/
theorem internalHomSheaf_isZero_of_isZero_target
    {A B : _root_.SheafOfModules.{u} (Tensor.ringSheaf Y.O)} (hB : IsZero B) :
    IsZero (RingedSite.internalHomSheaf Y A B) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext U s
  have hz := (_root_.SheafOfModules.overFunctor (Tensor.ringSheaf Y.O) U.unop).map_isZero hB
  exact congrArg _root_.SheafOfModules.Hom.val
    (hz.eq_of_tgt (⟨s⟩ : A.over U.unop ⟶ B.over U.unop)
      ⟨(0 : (RingedSite.internalHomSheaf Y A B).val.obj U)⟩)

/-- The internal Hom complex into a zero complex is zero: each of its terms is a product of
internal Hom sheaves into the zero terms of the target. -/
theorem sheafHomComplex_isZero_of_isZero_target
    (E : CochainComplex (_root_.SheafOfModules.{u} (Tensor.ringSheaf Y.O)) ℤ)
    {L : CochainComplex (_root_.SheafOfModules.{u} (Tensor.ringSheaf Y.O)) ℤ} (hL : IsZero L) :
    IsZero (RingedSite.sheafHomComplex Y E L).obj := by
  apply RingedSite.complex_isZero_of_terms
  intro n
  apply (IsZero.iff_id_eq_zero _).2
  refine RingedSite.homDegree_hom_ext Y n _ _ fun q ↦ ?_
  exact (internalHomSheaf_isZero_of_isZero_target Y
    ((HomologicalComplex.eval _ _ (n - q)).map_isZero hL)).eq_of_tgt _ _

end Zero

end DCAG.SheafOfModules

end
