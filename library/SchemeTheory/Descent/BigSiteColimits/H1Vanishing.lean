/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/H1Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.BigSiteColimits.CoproductSections

/-!
# Surjectivity on sections over an affine object

The one hypothesis of the cokernel step of a global presentation which is not formal is that
the presenting morphism is surjective on sections over the base, and over an affine object of
a big site of schemes that is the vanishing of the first cohomology of a quasi-coherent module
on an affine, Stacks 03DW.  This file reduces that surjectivity to ring-level descent along a
single faithfully flat morphism, in two steps, both of which are elementary once the
identifications they take as data are in hand.

The first step is the passage from a covering family to a single morphism.  A covering sieve of
an affine object does not contain the morphism out of the disjoint union of a covering family —
a sieve is closed under precomposition, not under coproducts — so the descent property
`SheafOfModules.JointlyDetectsRange` has to be stated over a family.  But if the family itself
covers one object `W` of the site, in such a way that restriction to the members is surjective
on the source and injective on the target, then a lift over each member assembles into a lift
over `W`; for `W` the disjoint union of a finite subfamily and the family its own pieces, both
conditions are the sheaf condition for that decomposition.  This is
`SheafOfModules.jointlyDetectsRange_of_detectsRange`, and it needs nothing else.

The second step is descent along the single morphism, and that is where the content is: an
element of the sections over the base whose restriction is a value of the presenting morphism is
already a value of it, because membership in the image of a map of modules descends along a
faithfully flat base change.  The ring-level statement is
`Module.Descent.mem_range_of_mem_range_of_baseChangeEquiv`, whose data is a pair of
isomorphisms identifying the sections over the covering object with the base change of the
sections over the base, compatible with the morphism.  Those identifications are what a
quasi-coherent module over an affine base supplies, and they are the hypotheses left open here.

No first cohomology of a Čech or Amitsur complex is computed on the way: the descent of
membership in an image along a faithfully flat base change is a degree-zero statement, and the
first cohomology of the kernel is already accounted for by the base-change identification of
the sections of the source, because flat base change commutes with kernels
(`Module.Descent.isBaseChange_ker`).

## Main results

* `SheafOfModules.surjective_val_app_of_epi_of_jointlyDetectsRange`: the shape the cokernel step
  of a global presentation consumes — surjectivity of an epimorphism on sections over a terminal
  object, given that every covering sieve of that object contains a family which jointly detects
  images.

## Implementation notes

The ring structures are passed as data rather than read off the structure sheaf.  A
`SheafOfModules.{m} R` has `R : Sheaf J RingCat`, so its sections carry a ring and nothing
more, while a base change needs a commutative ring and an algebra; on a big site of schemes
both are present, but only through `CategoryTheory.forget₂ CommRingCat RingCat`, which
instance search does not unfold.  The statements below therefore take the commutative rings,
the module structures over them, and the morphism of modules they make of the presenting
morphism, as explicit arguments, together with the equations identifying them with the
structure already on the sections.  Those equations are all that the proofs use, so the
identification is made once, where the structure sheaf is in hand.

Membership in `LinearMap.range` of a map of sections does not depend on which ring the map is
linear over, so no compatibility between the two scalar actions on a single module of sections
is required: `SheafOfModules.detectsRange_of_baseChangeEquiv` relates the given `A`-linear and
`B`-linear maps to the morphism of sheaves only through their values.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- **An epimorphism of sheaves of modules is surjective on sections over a terminal object**
as soon as every covering sieve of that object contains a family which jointly detects images.
This is `SheafOfModules.surjective_val_app_of_jointlyDetectsRange` with local surjectivity
replaced by the epimorphism property it is equivalent to. -/
theorem surjective_val_app_of_epi_of_jointlyDetectsRange {T : C} {P N : SheafOfModules.{m} R}
    [HasSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    (b : P ⟶ N) [Epi b]
    (hdet : ∀ S : Sieve T, S ∈ J T → ∃ (I : Type w) (V : I → C) (g : ∀ i, V i ⟶ T),
      (∀ i, S (g i)) ∧ JointlyDetectsRange.{w} b g) :
    Function.Surjective (b.val.app (op T)) :=
  surjective_val_app_of_jointlyDetectsRange.{w} b
    (DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi b) hdet

end SheafOfModules

end
