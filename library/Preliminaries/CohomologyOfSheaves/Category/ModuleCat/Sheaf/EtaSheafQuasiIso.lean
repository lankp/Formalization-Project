/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheafCohomology
import Preliminaries.Tags.StacksAttribute

/-!
# The décalage of an invertible ideal preserves quasi-isomorphisms

In Situation 0GT4 — a ringed space `(X, O_X)` together with a sheaf of ideals `ι : I ⟶ O_X`
which is invertible and a subsheaf — let `F` and `G` be cochain complexes of `I`-torsion-free
`O_X`-modules.  A map of complexes `a : F ⟶ G` induces a map `η_I a : η_I F ⟶ η_I G` of their
décalages, and this file proves Tag 0F8P: if `a` is a quasi-isomorphism then so is `η_I a`.

## Implementation notes

The hypothesis that `a` is a quasi-isomorphism is the one the word "too" in the source
statement presupposes; without it the conclusion is false, since the zero map from the zero
complex to a complex with nonvanishing cohomology is a map of `I`-torsion-free complexes whose
décalage has nonvanishing cohomology in the target.

The argument is the one of the source — the comparison of Tag 0F8N is compatible with maps of
complexes — carried out through the public characterizations of that comparison rather than
through its construction.  Naturality is established one layer at a time: on cocycle sheaves
(`etaCyclesIso_natural`), where both sides are maps into the fibre product `(η_I F)^n` and are
therefore determined by their two projections, and then on cohomology sheaves
(`etaHomologyMap_natural`), where the twisted projection to cohomology is an epimorphism.  The
conclusion does not use the isomorphism of Tag 0F8N itself: what is needed is that the map
`I^{⊗ n} ⊗ H^n(F) ⟶ H^n(η_I F)` is an epimorphism whose kernel is the twisted `I`-torsion, so
that an isomorphism `H^n(F) ≅ H^n(G)` descends to the two cohomology sheaves of the décalages
in both directions, and the two descents are mutually inverse by cancelling those epimorphisms.

Naturality of the ideal-power inclusion `I^{⊗ (n+1)} ⊗ M ⟶ I^{⊗ n} ⊗ M` in `M`, and the
naturality of the right unitor it rests on, are proved here from the public tensor-power
calculus; `EtaSheaf.lean` has both but privately.

As in `EtaSheaf.lean` and `EtaSheafCohomology.lean` the hypotheses are `Mono ι` together with
invertibility of `I`, that is condition (2) of Tag 0GT3 rather than condition (1) demanded by
Situation 0GT4.  This is formally weaker, hence the statements are formally stronger, and it is
the generalization sanctioned by the footnote to Situation 0GT4.

Two spellings of the structure sheaf of rings meet here, as in `EtaSheafCohomology.lean`, so a
composite that mixes `(η_I F).X n` with the projections of the fibre product defining it is
type-correct only at `default` transparency and no rewrite can act on it.  The naturality of
the cocycle comparison is therefore assembled as a chain of ground equations.

### Where Tag 0GTA is

Tag 0GTA states that in Situation 0GT4, for `M` in `D(O_X)` and `x ∈ X` with `O_{X,x}` nonzero,
if `H^i(M)_x` is finite free over `O_{X,x}` then `H^i(Lη_I M)_x` is finite free of the same
rank.  It is formalized, but not here: in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafStalk.lean`,
`DCAG.IdealTorsion.Eta.isFiniteFreeStalkOfRank_homology_derivedEtaOfRegular` states it under
the hypotheses of Situation 0GT4 themselves and
`DCAG.IdealTorsion.Eta.isFiniteFreeStalkOfRank_homology_leta` for the décalage built from
given termwise `I`-torsion-free resolutions, while the clause "of the same rank" — the
uniqueness of the common rank over a nonzero stalk, which is the only use of the hypothesis
`O_{X,x} ≠ 0` — is `DCAG.IdealTorsion.Eta.rank_homology_derivedEtaOfRegular_eq` under the
hypotheses of Situation 0GT4 themselves and
`DCAG.IdealTorsion.Eta.rank_homology_derivedEta_eq` in the generality of the former pair.
The functor `Lη_I` those
statements speak about is `DCAG.IdealTorsion.Eta.derivedEta`, with its Situation 0GT4 form
`DCAG.IdealTorsion.Eta.derivedEtaOfRegular`, in
`library/Preliminaries/CohomologyOfSheaves/Category/ModuleCat/Sheaf/EtaSheafDerived.lean`; those
carry Tag 0F8Q.

The complex-level content on which they rest is also in `EtaSheafStalk.lean`: the stalk form of
Tag 0F8N (`DCAG.IdealTorsion.Eta.etaCohomologyStalkEquiv`), the rank predicate at the
`ringStalk X x` spelling used by `EtaSheaf.lean` together with the uniqueness of the rank over a
nonzero stalk (`DCAG.IdealTorsion.Eta.IsFiniteFreeStalkOfRank` and its `rank_eq`), and the
conclusion that `H^i(F)_x` finite free of rank `r` forces `H^i(η_I F)_x` finite free of rank `r`
(`DCAG.IdealTorsion.Eta.isFiniteFreeStalkOfRank_etaHomology_of_homology`).

## References

* [Stacks Project, Tag 0F8P](https://stacks.math.columbia.edu/tag/0F8P)
* [Stacks Project, Tag 0F8N](https://stacks.math.columbia.edu/tag/0F8N)
* [Stacks Project, Tag 0GT4](https://stacks.math.columbia.edu/tag/0GT4)
* [Stacks Project, Tag 0GT3](https://stacks.math.columbia.edu/tag/0GT3)
* [Stacks Project, Tag 0GTA](https://stacks.math.columbia.edu/tag/0GTA)
* [Stacks Project, Tag 0F8Q](https://stacks.math.columbia.edu/tag/0F8Q)
-/

@[expose] public section

attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

open DCAG.SheafOfModules.Invertible (tensorRightFunctor_isEquivalence tensorPowerEquivalence powSuccIso tensorProductRightUnitor)

universe u v w

namespace DCAG.IdealTorsion.Eta

variable (X : RingedSpace.{u})

local notation "Oₓ" => (DCAG.SheafOfModules.Tensor.ringSheaf
  (CategoryTheory.ObjectProperty.FullSubcategory.mk X.presheaf X.IsSheaf))
local notation "𝒪" => SheafOfModules.unit Oₓ

end DCAG.IdealTorsion.Eta

end
