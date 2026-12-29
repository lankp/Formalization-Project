/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic

/-!
# Vanishing of higher cohomology from Čech vanishing on a basis

Let `X` be a ringed space, `Bas` a basis for its topology, and `Cov` a set of open coverings by
members of `Bas` whose finite intersections again lie in `Bas`, cofinal among the coverings of
every member of `Bas`. [Stacks, Tag 01EW] asserts that an `𝒪_X`-module `F` with vanishing
positive-degree Čech cohomology for every covering in `Cov` has `Hᵖ(U, F) = 0` for all `p > 0`
and all `U ∈ Bas`.

This file writes the vocabulary of that statement in library terms and carries out the parts of
the source's proof that can be done at this pin: the dévissage along an embedding `F → I` into an
injective module, and the long exact sequence of Čech cohomology that makes the quotient `I/F`
Čech-acyclic again. **No tag attribute is attached:** tag 01EW belongs to the cohomology
chapters and may be carried elsewhere in the tree.

What remains is stated as four hypotheses, listed in the implementation notes. Three of them are
the first half of the source's proof — [Stacks, Tag 01EP], [Stacks, Tag 01EU] and its degreewise
form — and the fourth is the long exact cohomology sequence for Mathlib's `ℕ`-indexed right
derived functors. None exists in Mathlib or in this repository at this pin.

## Main definitions

* `DCAG.CohomologyVanishing.OpenCover`, `DCAG.CohomologyVanishing.OpenCover.Refines`: a small
  family of opens covering a specified open, and refinement of such families.
* `DCAG.CohomologyVanishing.cechFunctor`,
  `DCAG.CohomologyVanishing.CechCohomologyIsZero`,
  `DCAG.CohomologyVanishing.HasVanishingHigherCech`: the Čech complex of a cover with
  coefficients in a sheaf of modules, vanishing of its cohomology in one degree, and vanishing in
  all positive degrees for all coverings of a given set.
* `DCAG.CohomologyVanishing.IsCohomologyDeltaFunctor`,
  `DCAG.CohomologyVanishing.CechAcyclicInjectives`,
  `DCAG.CohomologyVanishing.CechShortExact`,
  `DCAG.CohomologyVanishing.CechDevissageStep`: the hypotheses, one definition each.

## Implementation notes

**Cohomology indexing.** `Hⁿ(U, F)` is `Hgroup R U n F`, the `ℕ`-indexed Mathlib right derived
functor `CategoryTheory.Functor.rightDerived` of sections over `U`, as `Hgroup` is set up for
Stacks Tag 01E3 and as this tag's statement reads. The `ℤ`-indexed
`CategoryTheory.Functor.rightDerivedPlus` of
`StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective.lean` is *not* used
below; everything here is about the `ℕ`-indexed theory.

Results *do* transfer between the two indexings. `DCAG.DerivedIndexing.rightDerivedIso` is the
comparison `F.rightDerived n ≅ F.rightDerivedPlus (n : ℤ)`, with `isZero_rightDerived_obj_iff` and
`isZero_rightDerivedPlus_obj_iff` carrying vanishing both ways. So a `ℤ`-indexed input may be used
to discharge an `ℕ`-indexed obligation and conversely.

**The four hypotheses, and why they are hypotheses.**

* `IsCohomologyDeltaFunctor R U D` says that the cohomological δ-functor `D` (Stacks 010Q,
  `CategoryTheory.DeltaFunctor`) has degree-zero part `Γ(U, -)` and positive-degree parts the
  `Hⁿ(U, -)`. Equivalently: the long exact cohomology sequence over `U`. Mathlib's `ℕ`-indexed
  `Functor.rightDerived` has **no** long exact sequence at this pin — the only construction in
  the repository, `Functor.rightDerivedPlus_isDeltaFunctor_and_isUniversal` (Stacks 05TE),
  produces one for the `ℤ`-indexed `rightDerivedPlus`, and bridging the two indexings is exactly
  the missing comparison just mentioned.
* `CechAcyclicInjectives R Cov` is [Stacks, Tag 01EP].
* `CechShortExact R Cov` is the degreewise form of [Stacks, Tag 01EU] over the opens occurring in
  the Čech complexes, plus exactness of products in `AddCommGrpCat`.
* The surjectivity `Γ(V, I) → Γ(V, Q)` over the basis opens is [Stacks, Tag 01EU] itself.

**On the hypotheses of the source that are absent here.** The source's `Bas` is a basis, the
members of `Cov` are coverings by members of `Bas` closed under the finite intersections
occurring in their Čech complexes, and the coverings in `Cov` are cofinal among the coverings of
each member of `Bas`. Those three hypotheses are what one uses to *prove* the four above; once
those are hypothesized the three are not needed, so they do not appear. Dropping them makes the
theorems below strictly stronger than Tag 01EW, never weaker: any instance of the source's
statement is obtained from them by supplying the four hypotheses. `OpenCover.Refines` is defined
here, unused, because cofinality is the natural way to state them.

**The `HasProducts.{u} AddCommGrpCat.{w}` assumption.** `cechComplexFunctor` forms a product
indexed by `Fin (p + 1) → V.ι`, and `V.ι : Type u` while the coefficients live in
`AddCommGrpCat.{w}`, `w` the module universe. The instance holds whenever `u ≤ w`; it is carried
explicitly only because the module universe is kept independent of the universe of `X` (this tag's
own statement instead lets unification force the module universe to be at least `u`).

**Positional instance arguments.** None are needed in this file; the `Epi` transport along the
degree-zero natural isomorphism is done by an explicit factorization rather than by asking
instance synthesis to see through `Hfunctor`.

## References

* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
* [Stacks Project, Tag 01EV](https://stacks.math.columbia.edu/tag/01EV)
* [Stacks Project, Tag 01EU](https://stacks.math.columbia.edu/tag/01EU)
* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u w

namespace DCAG.CohomologyVanishing

/-- A small family of open subsets whose supremum is a specified open subset. -/
structure OpenCover (X : Type u) [TopologicalSpace X] where
  /-- The indexing type of the cover. -/
  ι : Type u
  /-- The open subset being covered. -/
  carrier : Opens X
  /-- The members of the cover. -/
  obj : ι → Opens X
  /-- The covering condition. -/
  iSup_eq : ⨆ i, obj i = carrier

namespace OpenCover

variable {X : Type u} [TopologicalSpace X]

/-- `V.Refines U` means that `V` and `U` cover the same open and every member of `V` is
contained in a member of `U`. -/
def Refines (V U : OpenCover X) : Prop :=
  V.carrier = U.carrier ∧ ∀ j, ∃ i, V.obj j ≤ U.obj i

end OpenCover

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat) [HasProducts.{u} AddCommGrpCat.{w}]

/-- The Čech complex of an open cover, with coefficients in a sheaf of modules: the Čech complex
of the underlying presheaf of abelian groups. -/
noncomputable def cechFunctor (V : OpenCover X) :
    SheafOfModules.{w} R ⥤ CochainComplex AddCommGrpCat.{w} ℕ :=
  SheafOfModules.toSheaf R ⋙ sheafToPresheaf _ _ ⋙ cechComplexFunctor V.obj

/-- Vanishing in degree `n` of the Čech cohomology of an open cover with coefficients in a
sheaf of modules. -/
def CechCohomologyIsZero (F : SheafOfModules.{w} R) (V : OpenCover X) (n : ℕ) : Prop :=
  IsZero (((cechFunctor R V).obj F).homology n)

/-- A sheaf of modules has vanishing higher Čech cohomology for a set `Cov` of open coverings if
`Ȟᵖ(V, F) = 0` for every `V ∈ Cov` and every `p > 0`. -/
def HasVanishingHigherCech (Cov : Set (OpenCover X)) (F : SheafOfModules.{w} R) : Prop :=
  ∀ V ∈ Cov, ∀ p : ℕ, 0 < p → CechCohomologyIsZero R F V p

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EnoughInjectives (SheafOfModules.{w} R)]

/-- **First hypothesis of `higherCohomology_isZero_of_cechDevissage`: the long exact cohomology
sequence over a fixed open `U`.** A cohomological δ-functor (Stacks 010Q) on `𝒪_X`-modules whose
degree-zero part is `Γ(U, -)` and whose positive-degree parts are the cohomology functors
`Hⁿ(U, -)`.

This does not exist at this pin for Mathlib's `ℕ`-indexed `CategoryTheory.Functor.rightDerived`;
see the implementation notes of this file. -/
structure IsCohomologyDeltaFunctor (U : Opens X)
    (D : DeltaFunctor (SheafOfModules.{w} R) AddCommGrpCat) where
  /-- The degree-zero part of `D` is sections over `U`. -/
  isoZero : D.functor 0 ≅ secF R U
  /-- The positive-degree parts of `D` are the cohomology functors over `U`. -/
  isoSucc : ∀ m : ℕ, D.functor (m + 1) ≅ Hfunctor R U (m + 1)

end DCAG.CohomologyVanishing
