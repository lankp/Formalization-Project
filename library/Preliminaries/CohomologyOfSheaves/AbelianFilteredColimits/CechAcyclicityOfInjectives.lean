/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/CechAcyclicityOfInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.AbelianFilteredColimits.CechComplexOfAFiniteFamily
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueCechVanishing
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.CohomologyOverAQuasiCompactOpen
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Čech acyclicity of injective abelian sheaves and of their filtered colimits

The two open clauses of Tag 0A37 need Stacks 01FF for abelian sheaves, which is proved modulo
its vanishing input `Hⁿ⁺¹(U, colimᵢ Eᵢ) = 0` for a filtered system of *injective* abelian
sheaves (`DCAG.Cohomology.AbelianColimit.isIso_colimit_post_H'functor_of_isCompact`).  This
file supplies the **Čech** half of that vanishing for abelian sheaves: the positive-degree Čech
cohomology of a filtered colimit of injective abelian sheaves vanishes for every finite cover by
quasi-compact opens.

That is one of the two hypotheses of Stacks 01EW; the other, cofinality of those covers, is
already available (`DCAG.Cohomology.Vanishing.exists_compactCover_refines`).  Stacks 01EW
itself is formalized only in the sheaves-of-modules spelling
(`DCAG.Cohomology.BasisCycles.isZero_hgroup_of_cech_isZero_on_basis`, stated for
`SheafOfModules R` and proved through `Hgroup R`, `abPresheaf R` and the cocycle staircase
`cechSurjKer_of_le`), so the step from the Čech vanishing proved here to the vanishing of
`Sheaf.H'` is *not* available and no declaration here carries the tag 0A37.

## Main results

* `isFlasque_of_injective`: **an injective abelian sheaf is flasque.**  This is the abelian form
  of the input that Stacks 01EP supplies for sheaves of modules; it needs none of the module
  machinery, because Stacks 01EA is already formalized for abelian sheaves as
  `DCAG.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective`.
* `isZero_cechComplex_homology_of_injective`: **the positive-degree Čech cohomology of an
  injective abelian sheaf vanishes**, by Stacks 09SZ, which is already abelian.

## Implementation notes

The sheaves are spelled `Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}` with
`X : Type u` carrying a topology, because that is the spelling in which the degree-zero input
Stacks 009F and the `δ`-functor instances are available; Stacks 01EA and 09SZ are stated for
`TopCat.Sheaf AddCommGrpCat.{u} X` with `X : TopCat`, which is the same category by a
semireducible `def`.  Crossing between them is definitional, but instance search does not
cross it within its heartbeat budget, so `isFlasque_of_injective` transports the `Injective`
instance by `assumption` and passes it explicitly.

A colimit of abelian sheaves is not computed as a colimit of presheaves, so `sheafToPresheaf`
does not preserve filtered colimits; it does so after composing with evaluation at a
quasi-compact open, by Stacks 009F.  All the opens occurring in the Čech complex of a cover by
quasi-compact opens are quasi-compact — the index type `Fin (n + 1)` of an intersection is never
empty, so (H2) applies — and a *finite* product of such evaluations is a coproduct, hence
preserves colimits.  This is the same argument as in `DCAG.Ch20.Sec18.Tag01FFVanishing`,
with the forgetful functor from sheaves of modules removed from the front.

## References

* [Stacks Project, Tag 01EA](https://stacks.math.columbia.edu/tag/01EA)
* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
* [Stacks Project, Tag 09SZ](https://stacks.math.columbia.edu/tag/09SZ)
* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.Basis (OpenCover)
open DCAG.Cohomology.Vanishing (compactCovers isCompact_coe_iInf)

universe u

namespace DCAG.Cohomology.AbelianVanishing

variable {X : Type u} [TopologicalSpace X]

/-! ### An injective abelian sheaf is flasque, hence Čech-acyclic -/

/-- **An injective abelian sheaf is flasque.**  Stacks 01EA for abelian sheaves says that the
restriction maps of an injective abelian sheaf are surjective, and a surjection of abelian
groups is an epimorphism. -/
@[sga "4 V 4.6" "special case"]
instance isFlasque_of_injective (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [Injective F] :
    TopCat.Sheaf.IsFlasque (X := TopCat.of X) F := by
  have hinj : @Injective (TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)) _ F := by assumption
  refine ⟨fun {U V} i => ?_⟩
  rw [AddCommGrpCat.epi_iff_surjective]
  exact @DCAG.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective
    (TopCat.of X) F hinj _ _ (leOfHom i.unop)

/-- **The positive-degree Čech cohomology of an injective abelian sheaf vanishes**, for every
family of open subsets: an injective abelian sheaf is flasque, and a flasque sheaf of abelian
groups has vanishing higher Čech cohomology by Stacks 09SZ. -/
theorem isZero_cechComplex_homology_of_injective {ι : Type u}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective F]
    (U : ι → Opens X) (p : ℕ) (hp : 0 < p) :
    IsZero (((cechComplexFunctor U).obj F.obj).homology p) :=
  DCAG.Cohomology.FlasqueCech.isZero_cechComplex_homology_of_isFlasque
    (X := TopCat.of X) F (⨆ i, U i) U rfl p hp

end DCAG.Cohomology.AbelianVanishing

end
