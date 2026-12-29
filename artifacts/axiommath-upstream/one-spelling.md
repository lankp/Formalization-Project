# The two packagings of the modules of an algebraic space

AxiomMath packages the small étale site of an algebraic space `X` with its structure sheaf
`𝒪_X` twice.  This repository keeps both packagings as AxiomMath has them, and the library
states their agreement.  This note records the two packagings, the statement, and the findings
of the attempts to reduce them to one, which are the reasons for this choice.

## The two packagings

The ringed site, in `StacksFrontier/AlgebraicGeometry/Spaces/RingedSite.lean`, on whose modules
the property layer (`QCoh`, `D_QCoh`, perfectness, support) is stated:

```lean
def smallEtaleRingedSite (hF : IsAlgebraicSpace B S hS F) : RingedSite.{u + 1, u, u} where
  C := SmallEtale B S hS F
  J := SmallEtale.topology B S hS F
  O := structureSheaf B S hS F hF

noncomputable abbrev Modules (hF : IsAlgebraicSpace B S hS F) := SheafOfModules.{m}
  ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
```

The ringed topos, in `StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRingedToposHom.lean`
and `SmallEtaleDerivedModulePullback.lean`, over whose structure sheaf the functor layer
(`Lf^*`, `Rf_*`, `⊗^L`, `RHom`) is stated:

```lean
noncomputable abbrev smallEtaleRingedTopos (X : AlgebraicSpaces B S hS) :
    RingedTopos.{u, u + 1, u} :=
  { C := SmallEtale B S hS X.1
    J := SmallEtale.topology B S hS X.1
    O := structureSheaf B S hS X.1 X.2 }

abbrev ringedToposStructureRingSheaf (X : AlgebraicSpaces B S hS) :
    Sheaf (SmallEtale.topology B S hS X.1) RingCat.{u} :=
  DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O
```

## The statement

`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Modules/RingedToposModules.lean`:

```lean
theorem AlgebraicGeometry.Space.sheafOfModules_ringedToposStructureRingSheaf
    (X : AlgebraicSpaces B S hS) :
    SheafOfModules.{m} (ringedToposStructureRingSheaf B S hS X) =
      Modules.{u, m} B S hS X.1 X.2 :=
  rfl
```

It holds by unfolding `smallEtaleRingedSite`, which is a `def`, and not up to reducible
unfolding: `ringedToposStructureRingSheaf` is typed on `SmallEtale.topology`, so the category
instance of its site is `ObjectProperty.FullSubcategory.category`, whereas `Modules` carries
`(smallEtaleRingedSite …).category`.  Instance search therefore does not identify the category,
abelian and derived-category structures of the two sides.  The library's `D X`
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Categories.lean`) is the derived category of the left-hand side,
and `D_eq_derivedModules` records, again by `rfl`, that it is the derived category of the
right-hand side; it cannot be obtained by rewriting with the statement, since the cast of the
category instance is refused.

## Why not one packaging

Three ways to a single packaging were tried in this repository.

**The site reducible.**  With `smallEtaleRingedSite` an `abbrev` and the topos built from it,
the two sides are equal up to reducible unfolding.  The site's projections then unfold to
`SmallEtale B S hS F`, `SmallEtale.topology B S hS F` and `structureSheaf B S hS F hF`
throughout AxiomMath: about 125 files needed repairs, and kernel timeouts
(`Groupoids/QuasicoherentAbelian`, `Morphisms/PseudoCoherent/ExtensionByZeroBaseChangeComparison`)
and elaboration timeouts remained.  Making the site reducible for instance search only
(`@[implicit_reducible]` at its definition, which 65 files of AxiomMath already arrange locally)
reproduces the same failures in `DirectImageAlgebraPullbackQuasicoherent` and
`ModulePullbackSectionGenerators`.

**The library on one spelling.**  With `D X` restated on `Modules`, `D` and `D_QCoh` agree up to
reducible unfolding, but AxiomMath's functor layer stays on the other spelling, and the proofs
that use it fail (`BaseChange/PullPush`, `RelativelyQuasiPerfect/…`, with 249 library modules
downstream).  The gap moves from the property layer to the functor layer.

**The topos as the topos of the site, the site opaque.**  With
`smallEtaleRingedTopos X := (smallEtaleRingedSite B S hS X.1 X.2).toRingedTopos` and
`ringedToposStructureRingSheaf` typed on `(smallEtaleRingedTopos B S hS X).J`, the statement
above holds by `with_reducible rfl`, as do the equalities of the `Category`, `Pretriangulated`,
`Abelian` and `HasDerivedCategory` instances of `D X` and `DerivedCategory (Modules …)`; the
second tier needed 8 files of AxiomMath and one instance (`HasProducts` on `Modules`).  The
third tier does not build: with 37 files of AxiomMath changed, a full pass still failed in 19,
three of which (marked *) were repaired afterwards, by class:

* `Category (SheafOfModules (structureRingSheaf …))` not found: `EtaleModuleUnitCompLaw`,
  `ModuleEtaleBaseChangeSetCube`, `EtaleModulePullbackTensorSections`,
  `EtaleModulePullbackUnitStructureSheaf`, `SmallEtaleBaseChangeChartUnit`*;
* other instances not found across the spellings: `RepresentedZariskiPullbackExact`,
  `Thickenings/InverseImageChartSections`, `PushforwardAlgebraOverOpenSubspace`,
  `DirectImageAlgebraIdentity`, `Perfect/RelativeTorAmplitudeDerivedStalks`,
  `Perfect/StalkPullbackComplex`, `Perfect/SingleDegreeFreeLocality`,
  `AlgebraPullbackQuasicoherent`,
  `Morphisms/PseudoCoherent/ExtensionByZeroKFlatResolution`;
* `rw` patterns spelled on `SmallEtale.topology`: `MeromorphicStalks`*,
  `GlobalSectionsRingHomChartFormula`, `ClosedImmersionStructureSharpInverseImage`;
* the algebraic-space hypothesis not read off the topos spelling:
  `SmallEtaleDerivedModulePullbackQuasicoherent`*;
* a kernel deterministic timeout at
  `Morphisms/PseudoCoherent/ExtensionByZeroBaseChangeComparison.lean:350`, a file the change
  does not touch.

`EtaleModuleUnitCompLaw` runs into the heartbeat limit without the local reducibility of the
site and into the maximum recursion depth with it.  The first class comes from
`structureRingSheaf` (`StructureMapSharp.lean`, used in 975 files of AxiomMath), typed on
`SmallEtale.topology` over a body on the site; typed on the site's topology it breaks its own
file, because the property layer's functors are typed on `Sheaf (SmallEtale.topology …)`.  The
design is commit `65551a57f` of the working repository, and its state with a green second tier
is commit `4840071f3`; this note holds their findings.

## How instance search sees the spellings

A topology reaches instance search in three spellings: `(smallEtaleRingedTopos B S hS X).J`,
`(smallEtaleRingedSite B S hS X.1 X.2).J` and `SmallEtale.topology B S hS X.1`.  With the topos
built from the site, one instance of a dummy class stated in each spelling and queried in each:

| query \ instance stated on | topos `.J` | site `.J` | `SmallEtale.topology` |
|---|---|---|---|
| topos `.J` | found | found | not found |
| site `.J` | found | found | not found |
| `SmallEtale.topology` | not found | not found | found |

The topos and the site share one key; `SmallEtale.topology` has another.  Mathlib's
`hasSheafCompose_of_preservesMulticospan` is declared with `priority := high`, so for
`HasSheafCompose` it is tried before instances at default priority, and a query it answers in
one spelling and not in another looks like a difference of keys; the dummy classes have no such
interference.
