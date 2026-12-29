/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StrictlyPerfectHomKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeStrictlyPerfect

public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.TensorTotalComplex
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Homology.Bifunctor
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Preliminaries.CohomologyOnSites.MayerVietorisAndHom.HomComplexMaps
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplex

public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs

/-!
# K-flatness of the internal Hom complex out of a strictly perfect complex

Let `(X, O_X)` be a ringed space and let `E` and `F` be complexes of `O_X`-modules with `E`
strictly perfect, so that **Stacks 08DM** represents the derived internal hom
`RSheafHom(E, F)` by the internal Hom complex `H = SheafHom(E, F)`. **Stacks 0GM5** asserts
that `H` is K-flat as soon as `F` is.

## How the argument runs

For an acyclic complex `G` of `O_X`-modules the source considers the canonical morphism of
[Stacks, Tag 0BYR]

`γ : Tot(G ⊗_{O_X} SheafHom(E, F)) ⟶ SheafHom(E, Tot(G ⊗_{O_X} F))`,

observes that `Tot(G ⊗ F)` is acyclic because `F` is K-flat, concludes that the target of `γ`
is acyclic, and finally proves that `γ` is an isomorphism by induction on the length of `E`,
through the termwise split short exact sequence `0 → σ^{≥a+1}E → E → σ^{≤a}E → 0` of
Homology, Section [Stacks, Tag 0118]. Acyclicity of the source of `γ` is then exactly what
K-flatness of `SheafHom(E, F)` asks about.

Every step is proved here; nothing is assumed. Only the quasi-isomorphy of `γ` is used, which
is weaker than the invertibility the source proves, and that is
`quasiIso_diagonalBetter_of_isFiniteFreeSummand`. The dévissage behind it is not run again on
the space: it is
`AlgebraicGeometry.RingedSite.tensorHomInterchange_quasiIso_of_isFiniteFreeSummand`, which
carries it out on an arbitrary ringed site for an arbitrary tensor factor and an arbitrary
target, and whose two hypotheses are letter for letter the boundedness and termwise hypotheses
`hE` and `hterm` carried here. The transport is `diagonalBetter_eq_tensorHomInterchange`,
identifying `γ` with the Stacks 0BYT interchange morphism of the ringed site of the opens of
`X`. Note that acyclicity of `G` plays no part in any of this.

That identification needs proof rather than `rfl`. The two morphisms have the same source and
the same target definitionally, because `DCAG.SheafOfModules.tensorTotal` and
`DCAG.SheafOfModules.sheafHomComplex` are the ringed-site constructions read on
`DCAG.SheafOfModules.ringedSite`; but `DCAG.SheafOfModules.diagonalTensorHom`, the first of
the two factors of `γ`, is extracted from an existence statement by choice, so it is pinned
down only by its characterisation on homogeneous local pure tensors. Both morphisms send
`k ⊗ φ` to `m ↦ k ⊗ φ(m)` with no sign, and
`DCAG.SheafOfModules.DiagonalBetterConstruction.hom_ext` turns that agreement into the
equality of the two.

The acyclicity of the target of `γ` is proved outright, and that is
`acyclic_sheafHomComplex_of_acyclic`: the internal Hom complex out of a strictly perfect
source carries a quasi-isomorphism of targets to a quasi-isomorphism
(`AlgebraicGeometry.RingedSite.homMap_quasiIso_of_isFiniteFreeSummand`, the engine of the
Stacks 08DM representation and the ringed-site form of the local statement
[Stacks, Tag 08C9]), the zero complex maps to an acyclic complex by a quasi-isomorphism, and
the internal Hom complex into the zero complex vanishes.

## Implementation notes

Strict perfectness of `E` is spelled exactly as in the Stacks 08DM carrier
`DCAG.SheafOfModules.strictlyPerfectHomComparison_isIso`: boundedness as the finiteness of
the set of degrees where `E` does not vanish, and the termwise condition as
`AlgebraicGeometry.RingedSite.IsFiniteFreeSummand`, the universe-polymorphic spelling of "a
direct summand of a finite free module". The reasons that spelling is forced are in the
implementation notes of that file.

Two spellings of the total tensor-product complex occur and both are needed. K-flatness
`DCAG.SheafOfModules.IsKFlat` is stated against `DCAG.SheafOfModules.Tensor.tensorComplex`,
the total complex of the sheafified tensor double complex, while the Stacks 0BYR comparison is
stated against `DCAG.SheafOfModules.tensorTotal`, the total complex of the presheaf-level
double complex sheafified degreewise. The bridge is
`AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex`, read on the ringed site of the
opens of `X`, and it is applied twice: once to the tensor product with `F` and once to the
tensor product with the internal Hom complex.

Two spellings of the ring sheaf also occur, and that is why
`acyclic_sheafHomComplex_of_acyclic` hands the quasi-isomorphy of `0 ⟶ T` to
`AlgebraicGeometry.RingedSite.homMap_quasiIso_of_isFiniteFreeSummand` positionally rather
than letting instance search find it. The statements here are read over
`DCAG.SheafOfModules.StructureSheafModules`, i.e. over
`DCAG.SheafOfModules.structureSheaf Rc`, which is
`(CategoryTheory.sheafCompose _ (forget₂ CommRingCat RingCat)).obj Rc`, while the ringed-site
statements are read over `AlgebraicGeometry.RingedSite.ringSheaf`, which is
`DCAG.SheafOfModules.Tensor.ringSheaf Rc`, the same sheaf written as an explicit pair. The
two are definitionally equal — proof irrelevance in the sheaf condition, after unfolding
`CategoryTheory.sheafCompose` — so unification identifies them, but instance search does not
unfold a plain definition and so does not see the local `QuasiIso (0 : 0 ⟶ T)` as an instance
of the one the ringed-site lemma asks for. Passing it as an argument puts the identification
back where unification can make it.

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
  refine RingedSite.homDegree_hom_ext Y n _ _ fun q => ?_
  exact (internalHomSheaf_isZero_of_isZero_target Y
    ((HomologicalComplex.eval _ _ (n - q)).map_isZero hL)).eq_of_tgt _ _

end Zero

end DCAG.SheafOfModules

end
