/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveHull/LocalKernelPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.ModulesOnSites.Presheaf.SheafInternalHomFirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import SchemeTheory.Divisors.Reflexive.Basic
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic

/-!
# The first assertion of Stacks 01CQ at `𝒢 = 𝒪_X`

Let `X` be a scheme and let `F` be an `𝒪_X`-module of finite presentation.  Then every point of
`X` has an open neighbourhood `U` on which the dual `F^∨ = SheafHom(F, 𝒪_X)` is the kernel of a
morphism between two finite direct sums of copies of `𝒪_U`.  This is the first assertion of
[Stacks, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ) at `𝒢 = 𝒪_X`, and it is the one
input that the reflexive-hull theory of
[Stacks, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH) and the reflexivity clause of
[Stacks, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF) need beyond their own hypotheses.

The proof is the Stacks Project's.  Finite presentation gives, on each member `U` of an open
cover, an exact sequence `𝒪_U^{⊕ m} ⟶ 𝒪_U^{⊕ n} ⟶ F|_U ⟶ 0`; that is Mathlib's
`SheafOfModules.QuasicoherentData` together with `SheafOfModules.Presentation.isColimit`.
Applying `SheafHom(-, 𝒪_U)` turns the cokernel into a kernel, because the internal Hom is left
exact in its first variable, and turns `𝒪_U^{⊕ k}` into `𝒪_U^{⊕ k}`, because it turns a
coproduct into a product — which for a finite index is again a direct sum — and because the dual
of `𝒪_U` is `𝒪_U`.  Those three facts are `ihomCokernelIsoKernel`, `ihomCoproductIsoProduct` and
`ihomUnitIso` of
`library/Preliminaries/ModulesOnSites/Presheaf/SheafInternalHomFirstVariable.lean`.

Neither integrality nor local Noetherianity is used: the statement holds for an arbitrary
scheme, and no coherence hypothesis replaces the finite presentation of `F`.

## Main definitions

* `HasLocalKernelPresentationDual X`: the first assertion of Tag 01CQ at `𝒢 = 𝒪_X`, as a
  predicate on `X`.  The 0EBH- and 0EBF-shaped statements of
  `StacksFrontier/AlgebraicGeometry/ReflexiveHull/CoherentDual.lean` rest on it; the theorem below
  supplies it for every scheme.
* `schemeRingedSite`: a scheme read as a ringed site, the shape in which the internal-Hom
  development of Chapter 18, Section 27 states its results.

## Implementation notes

The local presentation of `F` lives on the slice site `Opens(X)/U`, not on `Opens U`, because
that is where Mathlib's `QuasicoherentData` puts it; so the whole computation is carried out in
the category of modules over `𝒪_X|_U` on that slice, and no open subscheme is formed.  The one
step that has to cross between `U` and `X` is therefore the identification of `F^∨|_U` with the
dual of `F|_U` computed on the slice, which is Tag 0E8H, already in the tree as
`DCAG.SheafOfModules.InternalHom.internalHomOverIso`; `dualSheafOverIso` is that isomorphism
of presheaves of modules promoted along the fully faithful forgetful functor.

Two spellings of the sheaf of rings of the slice are in play: `X.ringCatSheaf.over U`, which is
what `SheafOfModules.over` produces and which `HasLocalKernelPresentationDual` is stated over,
and `DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U)`, which is the spelling the monoidal
structure — and hence `MonoidalClosed.ihom` — synthesizes for.  They are equal by `rfl`, both
being the structure presheaf reindexed along `Over.forget U` with commutativity forgotten, but
only the second is of the syntactic shape instance search needs; the statements below are
therefore phrased in the second and cross to the first by definitional unfolding, at the one
point where the two meet.

`HasLocalKernelPresentationDual` is stated with the finite direct sums indexed by `Fin m` and
`Fin n` and the target spelled `SheafOfModules.unit X.ringCatSheaf`, because that is the shape
`DCAG.SheafOfModules.isCoherent_of_locallyKernelFiniteCoproduct` consumes and the shape Tag
01CQ states; restating it with an arbitrary finite index type would need a reindexing at every
use.

**Why the tag of Tag 01CQ is withheld.**  That tag is stated for an arbitrary ringed space and an
arbitrary target `𝒢`, and it has two assertions.  The second — "in particular, if `𝒢` is
coherent then `SheafHom(F, 𝒢)` is coherent too" — is in the tree, for an arbitrary site, as
`DCAG.SheafOfModules.isCoherent_of_locallyKernelFiniteCoproduct`.  The first is proved here
only at `𝒢 = 𝒪_X` and only over a scheme, which is all the reflexive-hull theory needs.  The
inputs it is assembled from (`ihomCokernelIsoKernel`, `ihomCoproductIsoProduct` and
`ihomUnitIso`) are stated for an arbitrary target and an arbitrary site, so the general
statement is within reach of the same three lemmas plus Tag 0E8H's `internalHomOverIso`, which
is already stated for a ringed site; the tag belongs on that statement together with
`isCoherent_of_locallyKernelFiniteCoproduct`, not here.

## References

* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry DCAG.SheafOfModules.InternalHom

noncomputable section

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

/-! ### The predicate

`HasLocalKernelPresentationDual` — the first assertion of Stacks 01CQ at `𝒢 = 𝒪_X`, that the
dual of a finitely presented module is locally the kernel of a map between finite direct sums of
copies of the structure sheaf — is defined once, in
`StacksFrontier.AlgebraicGeometry.ReflexiveHull.CoherentDual`, and imported here.
`hasLocalKernelPresentationDual` below carries out the proof.
-/

/-- **A scheme as a ringed site**: the site of its opens with the structure sheaf.  This is the
shape in which the internal-Hom development of Chapter 18, Section 27 states its results. -/
public def schemeRingedSite (X : Scheme.{u}) : RingedSite.{u, u, u} where
  C := Opens ↥X
  J := Opens.grothendieckTopology ↥X
  O := X.sheaf

section

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.symmetricCategory SheafOfModules.monoidalClosed

/-- Modules on the slice site have finite biproducts: they are preadditive and have finite
products.  Mathlib does not make this an instance, and the finite direct sums of Tag 01CQ need
it. -/
instance hasFiniteBiproductsOver (X : Scheme.{u}) (U : X.Opens) :
    HasFiniteBiproducts
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U))) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end

end DCAG.AlgebraicGeometry.ReflexiveModules

end

end
