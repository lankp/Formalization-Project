/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ConstantSheafFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.SitesAndSheaves.Sheafification.LocalRepresentatives

/-!
# Finiteness of constant sheaves of modules

Let `(C, J)` be a site, `R` a ring and `M` an `R`-module. The constant sheaf of rings `R̲` is the
sheafification of the constant presheaf with value `R`, and the constant sheaf of modules `M̲` is
the sheafification of the constant presheaf of modules with value `M`, regarded as a sheaf of
`R̲`-modules. Stacks Tag 093N says that if the topos of sheaves on `C` is not empty, then

1. `M̲` is of finite type if and only if `M` is a finite `R`-module, and
2. `M̲` is of finite presentation if and only if `M` is a finitely presented `R`-module.

This file proves part (1), builds the exactness theory of the constant sheaf of modules functor,
and proves the forward implication of part (2). The converse implication of part (2) and the
resulting equivalence are in `DCAG.Ch18.Sec42.Tag093N`.

Non-emptiness of the topos is expressed, as in the source, by the existence of an object which is
not sheaf theoretically empty, i.e. an object `U` whose empty sieve is not a covering sieve
(Sites, Definition 04B5); this avoids any smallness hypothesis on the site.

## Implementation notes

**Universes.** The site (`u`, `v`) and the module universe (`w`) stay independent, as in the
source statement; `w` is the universe of the ring, of the modules and of the sheaves of modules
throughout, which is the generality in which Mathlib states `SheafOfModules.IsFiniteType`.
Nothing is specialised.

**Hypotheses.** Only `HasWeakSheafify` and `GrothendieckTopology.WEqualsLocallyBijective` for
`RingCat.{w}` and `AddCommGrpCat.{w}`, on `J` and on the slice topologies `J.over U`, are
assumed. These are exactly what is needed to *state* that `M̲` is a sheaf of modules over `R̲` and
that it is of finite type. Left exactness of abelian sheafification, i.e.
`HasSheafify J AddCommGrpCat.{w}`, is **derived** rather than assumed, from
`AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective` (Tag 03DB); it is therefore
introduced with `have` at each of the few places it is needed and never appears in a statement.

**Local surjectivity at an unrelated module universe.** The proof needs
`Presheaf.IsLocallySurjective J (toSheafify J P)` for `P` an abelian presheaf whose values lie in
`Type w` with `w` unrelated to `max u v`. Mathlib's instance `isLocallySurjective_toSheafify'`
requires the values to lie in `Type (max u v)`, but the instance in
`Mathlib/CategoryTheory/Sites/LocallyBijective.lean` deduces both local injectivity and local
surjectivity of `toSheafify` from `J.WEqualsLocallyBijective` with no universe restriction, and
that hypothesis is already part of the statement. So no separate construction is needed.

**Why the proof of part (1) is not symmetric.** The easy half constructs, from a finite spanning
family of `M`, a family of global sections of `M̲` restricted to each slice site, and checks that
the induced morphism from a free sheaf of modules is an epimorphism; the free index type is the
spanning family, and the covering family of the terminal object is the trivial one indexed by all
of `C` (`isFiniteType_of_finite`). The hard half starts from an arbitrary family of local
generators, has to replace the local sections by *constant* ones on a refinement
(`exists_cover_representatives`), and has to know that over a non sheaf theoretically empty
object distinct elements of `M` stay distinct (`constant_section_injective`). It then shows the
quotient of `M` by the span of the chosen elements has vanishing constant sheaf, which forces the
span to be everything.

**Exactness of the constant sheaf functor.** `constantModuleSheafFunctor` is exact, and this is
proved by reduction to the abelian case rather than by hand: composing with
`SheafOfModules.toSheaf` gives, *on the nose*, the composite of the forgetful functor
`ModuleCat R ⥤ AddCommGrpCat` with the constant abelian sheaf functor. Both factors of the latter
are exact, and `SheafOfModules.toSheaf` preserves limits and colimits
(Tag 03DB) and reflects isomorphisms, hence reflects them. `toSheafConstantIso` is `Iso.refl`,
which is Mathlib's `PresheafOfModules.sheafificationCompToSheaf` together with the fact that the
underlying abelian presheaf of the constant presheaf of modules on `M` is the constant presheaf
on `M`, an equality of functors that holds by `rfl`.

**Why `unitIsoConstantModuleSheaf` is proved by corepresentability.** The underlying abelian
sheaf of `SheafOfModules.unit R̲` is the sheafification of the constant presheaf of *rings*
composed with the forgetful functor to abelian groups, whereas the underlying abelian sheaf of
`R̲` as a constant sheaf of modules is the sheafification of the constant presheaf of abelian
groups. Comparing them directly would need the compatibility of sheafification with
`forget₂ RingCat AddCommGrpCat`, which the pinned Mathlib does not provide at an unrelated module
universe. The corepresentability argument avoids this entirely: the constant presheaf of modules
with value `R` *is* `PresheafOfModules.unit` of the constant presheaf of rings (by `rfl`), so the
sheafification adjunction gives `(R̲ ⟶ N) ≃ N.sections` naturally, which is the defining property
of `SheafOfModules.unit`.

**The hypotheses of part (2) are those of part (1).** Stacks proves (2) from (1) and Tag 082T,
which is the ringed-space case of Tag 01BP. The version of Tag 01BP in
`TensorExactnessSheafify.lean` assumes `HasBinaryProducts C`, `HasPullbacks C` and sheafification
on the twice iterated slice topologies, none of which Stacks requires of a site (Tag 00VH
deliberately avoids requiring fibre products). **None of the three is needed here**:

* `HasBinaryProducts C` entered only through the colimit preservation of restriction to a slice
  site, which is wanted by `SheafOfModules.Presentation.map` and `SheafOfModules.mapFreeIso`. For
  a *finite* presentation only finite coproducts are restricted, and restriction is an additive
  functor, so it preserves them unconditionally
  (`DCAG.SheafOfModules.SliceFinite.freeOverIso`).
* `HasPullbacks C` entered only through the restriction of a presentation along a morphism of the
  site, which is needed to refine the covering family on which the target is presented against
  the one on which the source is generated. Here the source is generated by finitely many
  *global* sections, so no refinement is needed and the presentation never moves
  (`DCAG.SheafOfModules.SliceFinite.isFiniteType_kernel_of_generatingSections`).
* The twice iterated slice hypotheses are not extra hypotheses at all: `((J.over U).over Z)` and
  `J.over Z.left` are equivalent sites via `CategoryTheory.Over.iteratedSliceEquiv`, so they
  follow from the once sliced ones
  (`DCAG.SheafOfModules.SliceFinite.hasSheafify_iteratedSlice`).

Part (2) is therefore faithful to the source, and the `@[stacks 093N "finite_presentation"]`
attribute sits on the equivalence in `DCAG.Ch18.Sec42.Tag093N`.

## References

* [Stacks Project, Tag 093N](https://stacks.math.columbia.edu/tag/093N)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DB](https://stacks.math.columbia.edu/tag/03DB)
* [Stacks Project, Tag 04B5](https://stacks.math.columbia.edu/tag/04B5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.SheafOfModules.Constant

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section FinitePresentation

variable {R : Type w} [Ring R]
variable [HasWeakSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The coproduct of `I` copies of `R` in `ModuleCat R`, for a finite type `I`, is the standard
finite free module `I → R`. -/
noncomputable def coprodIsoPi (I : Type w) [Fintype I] [DecidableEq I] :
    (∐ (fun _ : I => ModuleCat.of R R)) ≅ ModuleCat.of R (I → R) :=
  ModuleCat.coprodIsoDirectSum _ ≪≫
    (DirectSum.linearEquivFunOnFintype R I (fun _ => R)).toModuleIso

end FinitePresentation

end DCAG.SheafOfModules.Constant

end
