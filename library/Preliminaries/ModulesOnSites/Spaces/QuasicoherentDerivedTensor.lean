/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZeroComparison
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorQuasicoherentOnSite
import Preliminaries.Tags.StacksAttribute

/-!
# The derived tensor product of complexes with quasi-coherent cohomology on an algebraic space

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`, and let
`D_QCoh(𝒪_X) ⊆ D(𝒪_X)` be the full subcategory of Stacks 071X cut out by quasi-coherence of
every cohomology sheaf.  Stacks 08F5 asserts that this subcategory is closed under the derived
tensor product.  This file proves the closure for the two arguments that the development can
compute: a pair of quasi-coherent `𝒪_X`-modules placed in degree zero, one of which is K-flat
there.

For such a pair the derived tensor product *is* an ordinary tensor product placed in degree
zero — `DCAG.SheafOfModules.DerivedTensorProduct.tensorSingleIso` — so its cohomology sheaves
are `M ⊗_{𝒪_X} N` in degree zero and zero elsewhere, and quasi-coherence of the first is
Stacks 03L6 for a ringed site.  No resolution of a complex is involved, which is what makes the
case reachable; see "What is not proved" below.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.isQuasicoherentOnSite_sheafTensor`: Stacks 03L6
  in the spelling of the derived tensor product, the tensor product of two quasi-coherent
  sheaves of modules on a ringed site being quasi-coherent.

## Implementation notes

*The derived tensor product is a parameter, not a construction.*  `⊗^L_{𝒪_X}` enters as a term
`T : DCAG.SheafOfModules.DerivedTensorProduct` of the structure that packages a derived tensor
bifunctor with its K-flat comparisons, exactly as in
`DCAG.EtaleCohomology.ConstructibleFiniteTorDerivedCategory` of Stacks 03TQ, which takes the
same datum on the slices of a ringed site.  That structure is stated at
`AlgebraicGeometry.RingedSite.{u + 1, u, u}` and so is available over
`AlgebraicGeometry.Space.smallEtaleRingedSite`; what is *not* available there is an inhabitant,
and that is recorded under "What is not proved".

*The two spellings of the category of `𝒪_X`-modules.*  `AlgebraicGeometry.Space.Modules` is
stated over `AlgebraicGeometry.RingedSite.ringSheaf` of the small étale ringed site, and the
derived tensor product over `DCAG.SheafOfModules.Tensor.ringSheaf` of its structure sheaf.
The two are definitionally equal — both compose the structure sheaf with
`CategoryTheory.forget₂ CommRingCat RingCat` and the sheaf condition is a proposition — so
`AlgebraicGeometry.RingedSite.Modules (smallEtaleRingedSite B S hS F hF)` and
`AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF` are the same category by `rfl`, and no
transport appears below.  The same equality is what lets Stacks 03L6 in the spelling
`DCAG.SheafOfModules.TensorLocalProperties.tensorSheaf_isQuasicoherentOnSite`, whose tensor
product is `DCAG.SheafOfModules.Tensor.sheafTensor`, discharge quasi-coherence of
`DCAG.SheafOfModules.Tensor.sheafTensor`.

*Why the module universe is the universe of the schemes.*  Stacks 03L6 is used at a module
universe independent of the site's, so it applies on the small étale site at the module
universe `u` of the structure rings; the sheafification instances available there, from
`AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify`, are at that same universe.  The
equi-universe form `DCAG.SheafOfModules.isQuasicoherentOnSite_tensorSheaf` would demand
modules at `max (u + 1) u = u + 1` and does not apply.

*The cohomology of a single complex.*  `((DerivedCategory.singleFunctor _ 0).obj M).IsLE 0` and
`.IsGE 0` are Mathlib instances, so `DerivedCategory.isZero_of_isLE` and `isZero_of_isGE` give
the vanishing away from degree zero, and
`DerivedCategory.singleFunctorCompHomologyFunctorIso` the value at degree zero.  A zero sheaf of
modules is quasi-coherent by `SheafOfModules.IsQuasicoherentOnSite.of_isZero`, with no weak
Serre hypothesis.

## What is not proved

Stacks 08F5 for arbitrary `K` and `L` of `D_QCoh(𝒪_X)` is **not** proved here, and no
declaration below states it.  Four inputs are missing, each verified absent:

1. *No inhabitant of the derived tensor product.*  Both constructions —
   `DCAG.SheafOfModules.nonempty_derivedTensorProduct_of_exact` and
   `DCAG.DerivedTensor.RingedSite.exists_derivedTensorProduct` — are stated for a site with
   `CategoryTheory.SmallCategory`, that is for `AlgebraicGeometry.RingedSite.{u, u, u}`, whereas
   `AlgebraicGeometry.Space.smallEtaleRingedSite` is an
   `AlgebraicGeometry.RingedSite.{u + 1, u, u}`.  This is why `T` is a parameter.
2. *No K-flat resolutions.*  `DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution`
   (Stacks 06YS) carries the same `CategoryTheory.SmallCategory` hypothesis, so neither `K` nor
   `L` can be replaced by a complex on which `T.comparison` computes.  That is the reason the
   arguments here are single complexes, for which the comparison applies with no resolution:
   `DCAG.SheafOfModules.isKFlat_single_unit` does not help either, being stated for a
   structure sheaf at the universe `max u v = u + 1` of the site's objects rather than at `u`.
3. *Quasi-coherence is not known to be a weak Serre class.*  Any dévissage from single complexes
   to general ones reads cohomology sheaves of complexes with quasi-coherent terms, hence needs
   closure under kernels and cokernels.  For the small étale site of an algebraic space those
   are the hypotheses `(isQuasicoherentOnSite _).IsClosedUnderKernels` and
   `.IsClosedUnderCokernels` of Stacks 03M1 which
   `AlgebraicGeometry.Space.quasicoherentSheaves_isWeakSerreClass` carries and which this
   development never discharges; the only unconditional weak Serre class for
   `SheafOfModules.isQuasicoherentOnSite` is on a chaotic site with flat restrictions
   (`DCAG.SheafOfModules.isQuasicoherentOnSite_isWeakSerreClass`).
4. *No étale-pullback comparison for the derived tensor product.*  The route of the source —
   pull back along a surjective étale `φ : U → X` and invoke the case of a scheme — needs
   Stacks 079U for algebraic spaces, of which the development has only the ringed-space form
   `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`, and would land in
   `D(𝒪_U)` for the small étale site of `U`, not in the Zariski-based `D(𝒪_U)` of
   `DCAG.Duality.isQuasicoherent_homology_derivedTensor` (Stacks 08DX for a scheme).

## References

* [Stacks Project, Tag 08F5](https://stacks.math.columbia.edu/tag/08F5)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
* [Stacks Project, Tag 03L6](https://stacks.math.columbia.edu/tag/03L6)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w d

namespace DCAG.SheafOfModules.DerivedTensorProduct

open AlgebraicGeometry

section Underived

variable {X : AlgebraicGeometry.RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **Stacks 03L6 in the spelling of the derived tensor product.**  The tensor product
`DCAG.SheafOfModules.Tensor.sheafTensor` of two quasi-coherent sheaves of modules on a ringed
site is quasi-coherent.

This is `DCAG.SheafOfModules.TensorLocalProperties.tensorSheaf_isQuasicoherentOnSite`, whose
tensor product is `DCAG.SheafOfModules.Tensor.sheafTensor` and whose sheaf of rings is
`CategoryTheory.Sheaf.toRingCat`, read at the two spellings the derived tensor product uses,
namely `DCAG.SheafOfModules.Tensor.sheafTensor` over
`DCAG.SheafOfModules.Tensor.ringSheaf`.  The two tensor products and the two sheaves of rings
are definitionally equal, so the content is the cited theorem and nothing more.

The `CategoryTheory.GrothendieckTopology.HasSheafCompose` argument is supplied as
`AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat` rather than left to instance
search.  That is load-bearing and not cosmetic: the instance Mathlib finds is size-restricted
and leaves the universe of the module sections an unsolved metavariable, so the application dies
on a stuck `UnivLE` constraint, whereas this one keeps that universe free — which is exactly
what the ringed site of an algebraic space needs, its objects living one universe above its
sections.  Both quasi-coherence hypotheses are passed explicitly for the same reason: typeclass
matching does not cross the two spellings of the sheaf of rings, `Tensor.ringSheaf` not
unfolding to `Sheaf.toRingCat` at reducible transparency. -/
@[ega "I 9.1.1" "more general", ega "IV 8.2.7" "case A = O_S"]
theorem isQuasicoherentOnSite_sheafTensor
    (M N : AlgebraicGeometry.RingedSite.Modules.{u, v, w} X)
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).obj
      N).IsQuasicoherentOnSite :=
  @DCAG.SheafOfModules.TensorLocalProperties.tensorSheaf_isQuasicoherentOnSite
    _ _ X.J (AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat X) _ _
    X.O M N hM hN

end Underived

end DCAG.SheafOfModules.DerivedTensorProduct

end
