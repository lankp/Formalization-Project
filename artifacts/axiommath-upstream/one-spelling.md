# One spelling for the modules of an algebraic space

This note is an item for AxiomMath/Stacks's upstream list.  AxiomMath has two packagings of the
small étale site of an algebraic space with its structure sheaf.  The `𝒪_X`-modules of the one
are equal to those of the other only by default unfolding.  The functor layer (`Lf^*`, `Rf_*`,
`⊗^L`, `RHom`) is stated on one of them; the property layer (`QCoh`, `D_QCoh`, perfectness,
support) is stated on the other.  The note records:

* where the gap bites;
* two experiments that tried to close it, with their results;
* five repairs found on the way, which AxiomMath could take on their own merit;
* the request to upstream.

## The two packagings

The ringed site, in `StacksFrontier/AlgebraicGeometry/Spaces/RingedSite.lean`:

```lean
/-- The small étale site of the algebraic space `F`, endowed with its structure sheaf of
global regular functions, as a ringed site `(F_étale, 𝒪_F)`. -/
def smallEtaleRingedSite (hF : IsAlgebraicSpace B S hS F) : RingedSite.{u + 1, u, u} where
  C := SmallEtale B S hS F
  J := SmallEtale.topology B S hS F
  O := structureSheaf B S hS F hF
```

```lean
noncomputable abbrev Modules (hF : IsAlgebraicSpace B S hS F) := SheafOfModules.{m}
  ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
```

The ringed topos, in `StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRingedToposHom.lean`,
repeats the field list:

```lean
/-- The small étale ringed topos of an algebraic space. -/
noncomputable abbrev smallEtaleRingedTopos (X : AlgebraicSpaces B S hS) :
    RingedTopos.{u, u + 1, u} :=
  { C := SmallEtale B S hS X.1
    J := SmallEtale.topology B S hS X.1
    O := structureSheaf B S hS X.1 X.2 }
```

The functor layer is stated on the topos.  `StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedModulePullback.lean`
says why:

> `AlgebraicGeometry.Space.structureRingSheaf` is the same sheaf of rings reached through
> `AlgebraicGeometry.RingedSite.ringSheaf` of `AlgebraicGeometry.Space.smallEtaleRingedSite`. The
> two spellings *are* definitionally equal — `example : @ringedToposStructureRingSheaf =
> @structureRingSheaf := rfl` elaborates — so this abbreviation is not needed to state anything.
> What it is needed for is instance resolution, which matches up to reducible transparency and so
> does not see that equality: with the uses below rewritten to `structureRingSheaf`, the
> `Functor.HasLeftDerivedFunctor` instance arguments of
> `AlgebraicGeometry.Space.smallEtaleDerivedModulePullback` and of its comparison fail to
> synthesize. The spelling the ringed-topos pullback is stated at is therefore the one used
> throughout here.

```lean
abbrev ringedToposStructureRingSheaf (X : AlgebraicSpaces B S hS) :
    Sheaf (SmallEtale.topology B S hS X.1) RingCat.{u} :=
  Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O
```

```lean
abbrev smallEtaleDerivedModulePullback (f : X ⟶ Y)
    [(smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y)] :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
```

`QuasicoherentDerivedCategory`, `QcohDerived` and the perfectness and support properties are
stated on `Modules B S hS X.1 X.2`.

## Where it bites

A statement that uses both layers mentions the category of `𝒪_X`-modules twice.  The two
spellings are equal by `rfl`, but not by `with_reducible rfl`, so the following happens:

* **Instance search** does not identify the category, abelian and derived-category structures
  of the two spellings.  An instance found for one spelling is not used for the other.
* **The kernel.** One statement of FourierMukai, Remark 10.7 of [GL26], states the unit and
  counit squares of two adjunctions between `D_qc` categories.  Its hidden instance arguments
  are built in both spellings.  The kernel check of the direct proof
  `⟨fun E ↦ unit_mateEquiv_symm adj adj' _ E, fun A ↦ mateEquiv_counit_symm adj adj' _ A⟩`
  ran into a deterministic timeout at about 530 million heartbeats.  The same proof, stated
  through an abstract lemma on `Adjunction.MateUnitCounitSquares`, checks at once.
* **Bridges.**  FourierMukai keeps identities whose only content is the two spellings.  For
  example, in `FourierMukai/AlgebraicSpace/Supported/Koszul.lean`:

  ```lean
  /-- The category of `𝒪_X`-modules in AxiomMath's two spellings is the same (`rfl`). -/
  theorem modules_eq_ringedToposModules {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
      (X : AlgebraicSpaces B S hS) :
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) =
        Space.Modules.{u, u} B S hS X.1 X.2 := rfl
  ```

## Two experiments

### 1. One packaging in AxiomMath: the site reducible, the topos derived from it

The change to AxiomMath (two files):

```diff
--- a/StacksFrontier/AlgebraicGeometry/Spaces/RingedSite.lean
+++ b/StacksFrontier/AlgebraicGeometry/Spaces/RingedSite.lean
 /-- The small étale site of the algebraic space `F`, endowed with its structure sheaf of
-global regular functions, as a ringed site `(F_étale, 𝒪_F)`. -/
-def smallEtaleRingedSite (hF : IsAlgebraicSpace B S hS F) : RingedSite.{u + 1, u, u} where
+global regular functions, as a ringed site `(F_étale, 𝒪_F)`.  It is the one source of the small
+étale site, its topology and its structure sheaf: the small étale ringed topos
+`smallEtaleRingedTopos` is its underlying ringed topos, and both unfold reducibly to the same
+data. -/
+abbrev smallEtaleRingedSite (hF : IsAlgebraicSpace B S hS F) : RingedSite.{u + 1, u, u} where
--- a/StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRingedToposHom.lean
+++ b/StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRingedToposHom.lean
+public import StacksFrontier.CategoryTheory.Sites.Modules.LocallyRingedSites.Morphisms
-/-- The small étale ringed topos of an algebraic space. -/
+/-- The small étale ringed topos of an algebraic space: the ringed topos of its small étale
+ringed site `smallEtaleRingedSite`. -/
 noncomputable abbrev smallEtaleRingedTopos (X : AlgebraicSpaces B S hS) :
     RingedTopos.{u, u + 1, u} :=
-  { C := SmallEtale B S hS X.1
-    J := SmallEtale.topology B S hS X.1
-    O := structureSheaf B S hS X.1 X.2 }
+  (smallEtaleRingedSite B S hS X.1 X.2).toRingedTopos
```

**What it achieves.**  The following hold by `with_reducible rfl`:

* `Modules.{u, u} B S hS X.1 X.2 = SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)`;
* the same equality for the `Category` instances (`inferInstance` on each side);
* the same equality for the `Abelian` instances.

Deriving the topos from the site while the site stays a `def` is not enough.  It fails in
`SmallEtaleRingedToposHom.lean` itself: at `smallEtaleRingedToposHom`, instance search reports
"stuck at solving universe constraint `u =?= max (u + 1) ?u`" (on `UnivLE`).

**What it costs.**  Making `smallEtaleRingedSite` reducible removes a delta barrier that much of
AxiomMath relies on.  Every check below was run with the package's options
(`maxSynthPendingDepth = 3`).  These 11 files of `StacksFrontier/AlgebraicGeometry/Spaces/`
needed or still need repair before the modules up to the library's
`AlgebraicSpace/Categories.lean` were green:

| file | error |
|---|---|
| `QuasicoherentGrothendieck.lean` | "failed to synthesize instance … `WEqualsLocallyBijective AddCommGrpCat`": universe inference of the coefficient category |
| `PushforwardPresentationExact.lean` | `HasLimitsOfShape (Discrete WalkingPair) (Modules …)`: "(deterministic) timeout at `typeclass`" |
| `ModulePullbackFlatExact.lean` | `PreservesLimit (cospan σ.f σ.f) (modulePullback … ⋙ structureModuleStalkFunctor …)`: "(deterministic) timeout at `typeclass`" |
| `SmallEtaleModulePullbackCompIsoEtaleRestriction.lean` | "maximum recursion depth has been reached" in `rwa [← etaleSect_eq …] at key2` |
| `ModulePullbackSectionGenerators.lean` | "No goals to be solved": `rw` now closes the goal |
| `CoherentChartSectionsFinite.lean` | "Type mismatch": `simp only [Set.mem_ofPred_eq, chartRestrictLinear_smul]` no longer uses the lemma |
| `FinitePresentationGeneration/AffineExtensionCore.lean` | "failed to synthesize instance … `(cokernel ρ).IsFinitePresentation`" |
| `FinitePresentationGeneration/AssemblyGenerators.lean` | "failed to synthesize instance … `SheafOfModules.IsFinitePresentation (cokernel k.α)`" |
| `DirectImageAlgebraPullbackQuasicoherent.lean` | "(deterministic) timeout at `whnf`" and "at `isDefEq`, maximum number of heartbeats (200000)" |
| `SmallEtaleDerivedModulePullbackQuasicoherent.lean` | "don't know how to synthesize", then elaboration timeouts |
| `Groupoids/QuasicoherentAbelian.lean` | "(kernel) deterministic timeout" at `cokernelTransition_cocycle` and the next declaration |

`Perfect/PushforwardOfSupportedPerfect.lean` also fails ("Application type mismatch").  The
first six have repairs, listed below; the others were not diagnosed.  In the closure of the whole
library, about 4 800 further AxiomMath modules lie downstream of the failures and were not
compiled.

The kernel timeouts in `Groupoids/QuasicoherentAbelian.lean` show that a transparent site can
make kernel checks harder.  This route was stopped.

### 2. One spelling in FourierMukai: `D` on `Modules`

FourierMukai's derived category was restated from

```lean
abbrev D (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
```

to

```lean
abbrev D (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  DerivedCategory (Modules.{u, u} B S hS X.1 X.2)
```

AxiomMath was unchanged.

**What it achieves.**  The following hold by `with_reducible rfl`:

* `D B S hS X = DerivedCategory (Modules.{u, u} B S hS X.1 X.2)`;
* `(Dqc X).FullSubcategory = QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2`;
* the equality of the `Category` instances, and of the `Pretriangulated` instances, of the two
  sides.

The library's `pull`, `push`, `tensor` and internal hom are AxiomMath's functors read on the new
`D`.  They elaborate and kernel-check in under 0.2 s each.

**What it costs.**  AxiomMath's functor layer is typed on the topos spelling: `canon`,
`smallEtaleDerivedModulePullback`, `smallEtaleDerivedTensor` and
`smallEtaleDerivedPullbackTensorIso`.  Every proof that rewrites with its lemmas, or asks for an
instance on its morphisms, now crosses the spelling.  The first failures were:

* `BaseChange/PullPush.lean`:
  * "failed to synthesize instance of type class `Mono (((canon B S hS).idIso Y).hom.app N)`";
  * "`simp` made no progress … The target expression is not type-correct under the `implicit`
    transparency level";
  * a `rewrite` of a `canon` coherence "did not find an occurrence of the pattern".
* `RelativelyQuasiPerfect/BoxGeneration/BoxProduct.lean`: failed to synthesize an instance.
* `RelativelyQuasiPerfect/PushforwardInternalHom.lean`: a `rewrite` with
  `smallEtaleDerivedPullbackTensorIso` "did not find an occurrence of the pattern".

249 library modules lie downstream of these failures.  The gap moves from the property layer to
the functor layer; it does not close.

## Repairs AxiomMath can take on their own merit

These five changes repair the first six failures of experiment 1.  Each also builds against
AxiomMath as it is, and reads as an improvement.

1. **A `HasProducts` instance on `Modules`.**  It states, at the definition of `Modules`, a fact
   Mathlib already provides sectionwise.  It cuts a universe-polymorphic
   `∀ J, HasProducts (Modules …)` search that otherwise re-enters itself at each pending depth.
   That search timed out in `PushforwardPresentationExact.lean` and `ModulePullbackFlatExact.lean`;
   with the instance, both build unchanged.

   ```diff
   --- a/StacksFrontier/AlgebraicGeometry/Spaces/RingedSite.lean
   +++ b/StacksFrontier/AlgebraicGeometry/Spaces/RingedSite.lean
    * `AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective_over`: on every slice of
      the small étale ringed site, the local equivalences of presheaves of abelian groups are the
      locally bijective morphisms.
   +* `AlgebraicGeometry.Space.hasProducts_modules`: the `𝒪_F`-modules have the products indexed
   +  by types in the universe of their sections.
   @@
    noncomputable abbrev Modules (hF : IsAlgebraicSpace B S hS F) := SheafOfModules.{m}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))

   +/-- The category of `𝒪_F`-modules has all products indexed by types in the universe of its
   +module sections: Mathlib's limits of sheaves of modules, computed sectionwise. -/
   +instance hasProducts_modules (hF : IsAlgebraicSpace B S hS F) :
   +    Limits.HasProducts.{m} (Modules.{u, m} B S hS F hF) :=
   +  fun J => SheafOfModules.hasLimitsOfShape (Discrete J) _
   +
   ```

2. **An explicit coefficient category** in `QuasicoherentGrothendieck.lean`.  It no longer
   depends on the unifier inferring it from the expected type.

   ```diff
    theorem wEqualsLocallyBijective_smallEtaleRingedSite_addCommGrpCat :
        ((smallEtaleRingedSite B S hS F hF).J).WEqualsLocallyBijective
          AddCommGrpCat.{max (u + 1) m} :=
   -  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u} _
   +  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u}
   +    (A := AddCommGrpCat.{max (u + 1) m}) _
   ```

3. **Rewrite the goal with the characterizing lemma** in
   `SmallEtaleModulePullbackCompIsoEtaleRestriction.lean`, instead of folding the hypothesis back
   through it.  This avoids a definitional check between the carriers of
   `(etaleModulePullback …).obj M` and `M`.

   ```diff
   -    rwa [← etaleSect_eq B S hS h hh ((modulePullback B S hS g).obj M) U m,
   -      ← etaleSect_eq B S hS g hg M ((smallEtalePostcomp B S hS h hh).obj U),
   -      ← etaleSect_eq B S hS (h ≫ g) hhg M U] at key2
   +    simp only [etaleSect_eq]
   +    exact key2
   ```

4. **No `rfl` after `rw`** in `ModulePullbackSectionGenerators.lean`.  The closing `rfl` relies on
   unfolding that `rw`'s own `rfl` does not attempt.

   ```diff
      rw [modulePullbackHomFMap_app B S hS g M N u d s,
        PresheafOfModules.map_comp_apply N.val i.op j]
   -  rfl
   ```

5. **`rw` for a lemma whose instances `simp` does not match** in
   `CoherentChartSectionsFinite.lean`.

   ```diff
            smul_mem' := fun r x hx => by
   -          simp only [Set.mem_ofPred_eq, chartRestrictLinear_smul]
   +          simp only [Set.mem_ofPred_eq]
   +          rw [chartRestrictLinear_smul]
              exact P.smul_mem _ hx }
   ```

## The request

State the functor layer and the property layer of the modules of an algebraic space on one
spelling.  Either of the following would do:

* `smallEtaleDerivedModulePullback`, `smallEtaleDerivedModulePushforward`,
  `smallEtaleDerivedTensor`, `smallEtaleDerivedSheafHom`, their adjunctions and `canon` typed on
  `DerivedCategory (Modules B S hS X.1 X.2)`;
* `QuasicoherentDerivedCategory`, `QcohDerived` and the perfectness and support properties typed
  on `SheafOfModules (ringedToposStructureRingSheaf B S hS X)`.

Then a statement that uses both layers mentions one category, and instance search and the kernel
see one set of instances.  Experiment 1 shows that making `smallEtaleRingedSite` reducible is not
a cheap way to get there.

## References

* [GL26] the preprint registered under that key in `sources.toml`; Remark 10.7 (`rem:ff_descent`).
