/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/GlobalSheafCohomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.SitesAndSheaves.GlobalSections.CohomologyAtTheTerminalObject

/-!
# Cohomology over the whole space of a module sheaf is global abelian sheaf cohomology

For a sheaf of modules `F` on a ringed space, `Hgroup R ⊤ n F` — the `n`-th right derived functor
of sections over `⊤`, computed in `Mod(𝒪_X)` — is Mathlib's `Ext`-theoretic sheaf cohomology
`Sheaf.H` of the underlying abelian sheaf of `F`.

The isomorphism is a composite of two comparisons:
`DCAG.Cohomology.ModuleComparison.rightDerivedSectionsIsoCohomologyPresheaf`, which identifies
derived sections over an object of the site with the value of Mathlib's cohomology presheaf, and
`DCAG.Cohomology.TerminalCohomology.h'IsoH`, which identifies that value at a terminal object
with global sheaf cohomology. The terminal object of the site of opens is `⊤`.

## Main definitions

* `DCAG.Cohomology.ModuleComparison.hgroupTopIsoSheafH` and `hgroupTopAddEquivSheafH`: the
  composite comparison, as an isomorphism in `AddCommGrpCat` and as an additive equivalence.

## Main results

* `DCAG.Cohomology.ModuleComparison.isZero_hgroupTop_iff_subsingleton_sheafH`: the two models
  vanish together.

## Implementation notes

The second factor of the comparison is a choice, so no compatibility in degree zero with the
canonical map to the right derived functor is claimed; the intended use is the transport of
vanishing.

`Sheaf.H` carries a universe for its `Ext`-groups that is independent of the universe of the
site, and the comparison exists only when the two agree; both are pinned to `u` here, as
everywhere in this development.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.Cohomology.ModuleComparison

section RingedSpace

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasInjectiveResolutions (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- **Cohomology over `⊤` of a module sheaf is global abelian sheaf cohomology.** The degree-`n`
cohomology of `F` over the whole space, computed by deriving sections in `Mod(𝒪_X)`, is the
degree-`n` sheaf cohomology of the underlying abelian sheaf of `F`. -/
def hgroupTopIsoSheafH (n : ℕ) (F : SheafOfModules.{u} R) :
    Hgroup R ⊤ n F ≅
      AddCommGrpCat.of (Sheaf.H.{u} ((SheafOfModules.toSheaf.{u} R).obj F) n) :=
  rightDerivedSectionsIsoCohomologyPresheaf (Opens.grothendieckTopology X) R (⊤ : Opens X) n F ≪≫
    TerminalCohomology.h'IsoH (Opens.grothendieckTopology X)
      ((SheafOfModules.toSheaf.{u} R).obj F) n (⊤ : Opens X) TerminalCohomology.topIsTerminal

/-- The comparison `hgroupTopIsoSheafH`, read as an additive equivalence of the underlying
groups. -/
def hgroupTopAddEquivSheafH (n : ℕ) (F : SheafOfModules.{u} R) :
    Hgroup R ⊤ n F ≃+ Sheaf.H.{u} ((SheafOfModules.toSheaf.{u} R).obj F) n :=
  (hgroupTopIsoSheafH R n F).addCommGroupIsoToAddEquiv

/-- **The two models of global cohomology vanish together.** -/
theorem isZero_hgroupTop_iff_subsingleton_sheafH (n : ℕ) (F : SheafOfModules.{u} R) :
    IsZero (Hgroup R ⊤ n F) ↔
      Subsingleton (Sheaf.H.{u} ((SheafOfModules.toSheaf.{u} R).obj F) n) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  exact ⟨fun _ => (hgroupTopAddEquivSheafH R n F).toEquiv.symm.subsingleton,
    fun _ => (hgroupTopAddEquivSheafH R n F).toEquiv.subsingleton⟩

end RingedSpace

end DCAG.Cohomology.ModuleComparison

end
