/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatTransport
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.KFlat.TwoOutOfThreeShortExact
import Preliminaries.Tags.StacksAttribute

/-!
# Pullback of K-flat complexes along a morphism of ringed topoi

Let `f : (Sh(C'), O') ⟶ (Sh(C), O)` be a morphism of ringed topoi and let `K` be a K-flat
complex of `O`-modules with flat terms.  Then `f^*K` is a K-flat complex of `O'`-modules.

## Implementation notes

The three hypotheses of `kFlat_pullbackComplex` are exactly the three results of the source's
proof that are about something other than K-flatness.  **One of the three is now proved in the
tree, and the other two are not:**

* `PullbackPreservesIsFlat f` is Stacks Tag 05VD, the SGA 4 statement that pullback along a
  morphism of ringed topoi preserves flatness of a module.  No declaration in either tree
  concludes it.
* `PullbackPreservesShortExact f` is Stacks Tag 0G6R, that pullback keeps a short exact
  sequence of modules short exact when its third term is flat.  In the source it is deduced
  from 05VD and 03EX; `DCAG.PullbackFactorization` builds the
  factorization that deduction runs through.  No declaration in either tree concludes it.
* `CyclesIsFlat O` is Stacks Tag 0G7C, that the cycles of an acyclic K-flat complex with flat
  terms are flat.  This one **is** discharged, unconditionally and for every
  `RingedTopos.{v₁, u₁, w₁}` with the three universes independent, by
  `DCAG.Sheaves.DerivedPullback.KFlatPullback.cyclesIsFlat`.
  That same development restates
  `kFlat_pullbackComplex` on the two remaining hypotheses, and gives the acyclic case of
  Tag 0G7E on `PullbackPreservesIsFlat` alone.

**The morphism-of-sites hypothesis.**  `AlgebraicGeometry.RingedToposSiteHom` asks only that the
underlying functor `f.u` be *continuous*; left exactness of `f⁻¹` is not a field of it, and
`AlgebraicGeometry.RingedToposSiteHom.toToposHom` takes `f.u.IsMorphismOfSites Y.J X.J` as a
separate argument precisely for that reason.  Both 05VD and 0G6R are statements about a
morphism of *ringed topoi*, whose definition in the source includes that exactness, and both
are **false** for a merely continuous `f.u`: taking the one-point site over the source
`WalkingParallelPair`, both sides carrying the topology `⊥`, makes `f^*` a cokernel functor,
under which a flat module of ranks `1` and `3` on the two objects pulls back to `ℤ/2`.
So `PullbackPreservesIsFlat` and `PullbackPreservesShortExact` each carry
`f.u.IsMorphismOfSites Y.J X.J` as a hypothesis, and the results that consume them carry it
too.  `CyclesIsFlat` mentions no morphism and needs no such hypothesis.

`Functor.isMorphismOfSites_iff_preservesFiniteLimits` identifies that hypothesis with left
exactness of `f⁻¹` on sheaves of sets, and
`Functor.isMorphismOfSites_of_isFiltered_op` (Stacks 00X5) and
`Functor.isMorphismOfSites_of_isTerminal` (Stacks 00X6) are the two standard ways to supply
it.

Everything else in the source's proof is discharged here.  The shape of the argument:

1. Resolve `K` by `DCAG.SheafOfModules.KFlatResolution.exists_resolution_colimit`: a termwise
  surjective
   quasi-isomorphism `α : colim D ⟶ K` out of the colimit of a sequence of bounded above
   complexes of flat modules.  That presentation — rather than K-flatness of `colim D` — is
   what survives `f^*`, which is why 06YS is used in that form.
2. `Λ := colim D` is K-flat with flat terms, by 06YQ/06YR and 03EU.
3. `M := ker α` sits in a short exact sequence `0 ⟶ M ⟶ Λ ⟶ K ⟶ 0` of complexes.  Its terms
   are flat by Tag 03EY, it is K-flat by Tag 0G7B, and it is acyclic because `α` is a
   quasi-isomorphism.
4. `f^*M` is K-flat by `kFlat_pullbackComplex_of_isFlat_cycles`, using 0G7C for the cycles;
   `f^*Λ` is K-flat by the engine.
5. Pulling the sequence back stays short exact (0G6R, degreewise), and Tag 0G7B then gives
   K-flatness of `f^*K`.

The acyclic case is read through `CochainComplex.truncLE` rather than through a second
application of the resolution ladder: a complex is the sequential colimit of its canonical
truncations (`DCAG.SheafOfModules.truncLECocone_isColimit`), the `n`-th of which is
bounded above by `n` and has terms `K^i` for `i < n`, the cycles in degree `n`, and zero
above — so flat terms and flat cycles are exactly what the engine needs.  Acyclicity of `M`
enters only through 0G7C.

**Tagging.**  Stacks 0G7E has three clauses.  Exactly one of them is covered here, and the
covering set is deliberately partial:

* "degreewise pullback" is the clause asserting the `PreservesZeroMorphisms` instance of the
  module pullback — the thing that makes the degreewise pullback functor on complexes exist.
  `pullbackTopos_preservesZeroMorphisms` below *is* that statement, carries no hypothesis the
  source lacks, and is proved; it carries the tag.
* "K-flatness" is the clause asserting K-flatness of `f^*K`, which is `kFlat_pullbackComplex`
  below.  **Untagged**, because it carries `PullbackPreservesIsFlat` and
  `PullbackPreservesShortExact`, two `Prop` hypotheses the source does not have and which no
  declaration in either tree concludes.
* "flat terms" is the clause asserting flatness of the pulled-back terms, which *is*
  Stacks 05VD, i.e. `PullbackPreservesIsFlat` itself.  **Untagged**, for the same reason.

**Universes.** Both ringed topoi are taken at `RingedTopos.{u, u, u}`: the object, morphism
and section universes agree. This narrowing is **inherited, not chosen here**, and it is forced
**three** independent ways:

* `SheafOfModules.pullback`, which requires both sites to be small in the universe of the
  sections of the structure sheaves;
* Tag 03EX, through the extension-by-zero resolutions its proof runs through;
* `CategoryTheory.Functor.IsMorphismOfSites`, the hypothesis `hmos` below is stated with: it is
  declared for `{C D : Type u}` with `SmallCategory` on both, so it collapses the object and
  morphism universes of the two sites as well.  This third forcing is the one that bites on the
  *hypothesis* rather than on the conclusion, and it is also recorded in the implementation
  notes of `DCAG.PullbackFactorization`.

The same narrowing is carried by the already-tagged chain this file sits on (`06YS`, `03EX`,
`03EY`, `0G7B`), which take their tags under collapsed universes while the Stacks statements
have independent ones.

## References

* [The Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
* [The Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
* [The Stacks Project, Tag 0G6R](https://stacks.math.columbia.edu/tag/0G6R)
* [The Stacks Project, Tag 0G7C](https://stacks.math.columbia.edu/tag/0G7C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

namespace DCAG.Sheaves.DerivedPullback.KFlatPullback

/-- Weak sheafification of abelian presheaves, from the global instance
`DCAG.SheafOfModules.coefficientSheafification`. It is made a local instance of high priority
so that the declarations below find it rather than the section variable
`[HasSheafify X.J AddCommGrpCat.{u}]`, and so do not depend on that variable. -/
private abbrev hasWeakSheafifyAddCommGrpCatKFlat (X : AlgebraicGeometry.RingedTopos.{u, u, u}) :
    HasWeakSheafify X.J AddCommGrpCat.{u} :=
  inferInstance

/-- Sheafification of abelian presheaves, from the global instance
`DCAG.SheafOfModules.coefficientSheafification`, made a local instance of high priority for the
same reason. -/
private abbrev hasSheafifyAddCommGrpCatKFlat (X : AlgebraicGeometry.RingedTopos.{u, u, u}) :
    HasSheafify X.J AddCommGrpCat.{u} :=
  inferInstance

attribute [local instance high] hasWeakSheafifyAddCommGrpCatKFlat hasSheafifyAddCommGrpCatKFlat

/- Since Mathlib v4.35.0 instance search would reach the section variable
`HasSheafify X.J AddCommGrpCat` through `instHasWeakSheafifyOfHasSheafify`, making it a
hypothesis of the declarations below; erasing the bridge restores the pre-bump behaviour. -/
attribute [-instance] instHasWeakSheafifyOfHasSheafify

variable {X Y : AlgebraicGeometry.RingedTopos.{u, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Pullback of sheaves of modules preserves zero morphisms, being additive.  This is what
makes the degreewise pullback functor on complexes available. -/
@[stacks 0G7E "degreewise pullback"]
instance pullbackTopos_preservesZeroMorphisms
    (f : AlgebraicGeometry.RingedToposSiteHom X Y) :
    (show SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) from
        f.pullbackTopos).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive f.pullbackTopos

/-- The degreewise pullback of complexes of modules along a morphism of ringed topoi. -/
abbrev pullbackComplex (f : AlgebraicGeometry.RingedToposSiteHom X Y) :
    CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  (show SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) from
      f.pullbackTopos).mapHomologicalComplex (ComplexShape.up ℤ)

/-! ### The three inputs the source's proof takes from elsewhere -/

/-- **Stacks Tag 05VD** for the pullback of modules along a morphism of ringed topoi:
*if* the underlying continuous functor is a morphism of sites — so that `f` really is a
morphism of ringed topoi and `f⁻¹` is exact — then pullback preserves flatness.

The morphism-of-sites hypothesis is part of the statement of the source, and it cannot be
dropped: `AlgebraicGeometry.RingedToposSiteHom` asks only for continuity of `f.u`, and for a
merely continuous functor `f^*` need not be exact and the conclusion is false.  See the
implementation notes. -/
def PullbackPreservesIsFlat (f : AlgebraicGeometry.RingedToposSiteHom X Y) : Prop :=
  f.u.IsMorphismOfSites Y.J X.J →
    ∀ M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O),
      AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.O) M →
        AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.O)
          (f.pullbackTopos.obj M)

/-- **Stacks Tag 0G6R**: for a morphism of ringed topoi — the underlying continuous functor
being a morphism of sites — pullback keeps a short exact sequence of modules short exact when
its third term is flat.

As for `PullbackPreservesIsFlat`, the morphism-of-sites hypothesis is part of the statement of
the source and cannot be dropped. -/
def PullbackPreservesShortExact (f : AlgebraicGeometry.RingedToposSiteHom X Y) : Prop :=
  f.u.IsMorphismOfSites Y.J X.J →
    ∀ T : ShortComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)),
      T.ShortExact → AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.O) T.X₃ →
        (@ShortComplex.map
          (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
          inferInstance inferInstance inferInstance inferInstance T f.pullbackTopos
          (Functor.preservesZeroMorphisms_of_additive f.pullbackTopos)).ShortExact

section Cycles

-- `CyclesIsFlat` is stated at arbitrary universes, where only the section bridge applies.
attribute [local instance] instHasWeakSheafifyOfHasSheafify

universe v₁ u₁ w₁

variable
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O)
      (ComplexShape.up ℤ)]

/-- **Stacks Tag 0G7C**: the cycles of an acyclic K-flat complex with flat terms are flat.

This one is a statement about a single ringed topos and mentions no morphism, so — unlike
`PullbackPreservesIsFlat` and `PullbackPreservesShortExact` — it carries no
morphism-of-sites hypothesis.

Its three universes are independent of one another and of the `RingedTopos.{u, u, u}` the rest
of this file is written over, so the predicate can be read at an
`AlgebraicGeometry.RingedTopos.{u, u + 1, u}`; setting all three to `u` gives the form
`kFlat_pullbackComplex` below consumes. -/
def CyclesIsFlat (O : AlgebraicGeometry.RingedTopos.{v₁, u₁, w₁})
    [O.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
    [HasSheafify O.J AddCommGrpCat.{w₁}]
    [O.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
    [(DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w₁, w₁, w₁} O.O).Additive]
    [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w₁, w₁, w₁} O.O).obj M).Additive]
    [∀ (K₁ K₂ :
        CochainComplex (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf O.O)) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w₁, w₁, w₁} O.O)
        (ComplexShape.up ℤ)] : Prop :=
  ∀ M : CochainComplex (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf O.O)) ℤ,
    M.Acyclic → DCAG.SheafOfModules.KFlat O.O M →
      (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v₁, u₁, w₁, w₁} (O := O.O) (M.X i)) →
      ∀ n : ℤ,
        AlgebraicGeometry.SheafOfModules.IsFlat.{v₁, u₁, w₁, w₁} (O := O.O) (M.cycles n)

end Cycles

end DCAG.Sheaves.DerivedPullback.KFlatPullback

end

end
