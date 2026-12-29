/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/OneDimensionalLocal/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Higher direct images from a retrocompact open of a one-dimensional scheme

Let `X` be a scheme all of whose local rings are Noetherian of dimension at most one and let
`U ⊆ X` be a retrocompact open with inclusion `j = U.ι`. [Stacks, Tag 09N8] asserts that
`R ᵖ j_* ℱ = 0` for `p > 0` and every quasi-coherent `𝒪_U`-module `ℱ`.

The source's proof has three steps. Vanishing is checked at stalks; formation of `R ᵖ j_*`
commutes with the flat base change `Spec 𝒪_{X,x} ⟶ X`, which reduces the question to the
spectrum of a Noetherian local ring of dimension at most one; and over such a ring the
preimage of `U` is an *affine* open, so the vanishing is [Stacks, Tag 01XC].

This file proves the middle step's geometry and the reduction, and assembles the tag from
three hypotheses, each the statement of a result that does not exist in Mathlib or in this
repository at this revision. They are listed in the implementation notes.

## Main results

* `AlgebraicGeometry.isZero_of_forall_isZero_stalk`: a sheaf of modules on a scheme with
  vanishing stalks is a zero object.
* `DCAG.AlgebraicGeometry.OneDimensionalLocal`'s
  `higherDirectImageVanishingAffine_of_rightDerivedPlus`: the first hypothesis follows from
  [Stacks, Tag 01XC] in its `ℤ`-indexed form, so it does not matter which indexing that tag is
  eventually proved in.

## Main definitions

The three hypotheses, one definition each:

## Implementation notes

**Cohomology indexing.** `R ᵖ j_*` is the `ℕ`-indexed `CategoryTheory.Functor.rightDerived` of
`AlgebraicGeometry.Scheme.Modules.pushforward`, as [Stacks, Tag 09N8] is stated in this
development. It is *not* the `ℤ`-indexed `CategoryTheory.Functor.rightDerivedPlus`. The two are
nevertheless interchangeable in non-negative degrees: `DCAG.DerivedIndexing.rightDerivedIso`
is the comparison isomorphism and
`DCAG.DerivedIndexing.isZero_rightDerived_obj_iff` transports vanishing both ways. All three
hypotheses below are therefore stated in the `ℕ`-indexing, to match the conclusion; that this
costs nothing is recorded for the first of them by
`higherDirectImageVanishingAffine_of_rightDerivedPlus`, which derives it from the `ℤ`-indexed
form, and the same two-line argument serves for the other two.

**The three hypotheses, and why they are hypotheses.**

* `HigherDirectImageVanishingAffine` is [Stacks, Tag 01XC]: for an affine morphism `q` and a
  quasi-coherent `G`, `R ⁿ q_* G = 0` for `n > 0`. Mathlib has no vanishing theorem for the
  higher direct images of any morphism, and this repository has none either: the nearest
  results are `DCAG.AlgebraicGeometry.DerivedPushforward.*`, which treat only degree zero,
  and `DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj`, which is the formal vanishing in
  *negative* degrees. Proving it is the affine-cohomology vanishing of [Stacks, Tag 01XB],
  which belongs to the cohomology-of-schemes chapter.
* `FlatBaseChangeVanishing` is the half of [Stacks, Tag 02KH] part (1) that this proof uses:
  for a cartesian square with `g` flat and `f` quasi-compact and quasi-separated, vanishing of
  `R ⁿ f'_* (g')^* G` forces vanishing of `g^* R ⁿ f_* G`. Stating only the implication rather
  than the base-change isomorphism makes the hypothesis strictly weaker, hence the theorem
  strictly stronger. Only the *degree-zero* case of Tag 02KH is available here
  (`DCAG.AlgebraicGeometry.PicardBaseChange.isPushout_appTop_baseChange`, and over a field
  `DCAG.AlgebraicGeometry.ProperGeomConnected.isPushout_appTop_fieldBaseChange`), and
  degree zero is of no use for a statement about `p > 0`.
* `PullbackFromSpecStalkDetectsStalk` is [Stacks, Tag 0098] — the stalk of a pullback of
  sheaves of modules — specialized to `g = X.fromSpecStalk x`, where the stalk of
  `Spec 𝒪_{X,x}` at its closed point is `𝒪_{X,x}` itself and the tensor product is therefore
  trivial, so that `(g^* M)` vanishing forces `M_x` to vanish. The repository proves Tag 0098
  as `PullbackStalkTensor.stalkPullbackTensorIso`, for the explicit tensor-formula model of the
  pullback and only for `TopCat.{0}`, so that one does not apply to `Scheme.{u}`.

  A second proof, `RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv`
  (`library/Preliminaries/SheavesOnSpaces/RingedSpace/ModulePullbackStalkAdjunction.lean`, carrying
  `@[stacks 0098]`), *does* apply, and **is importable**: it is for the adjunction-defined
  pullback — the functor `Scheme.Modules.pullback` computes — at an arbitrary universe `u`, and
  it discharges this hypothesis outright, with no `set_option` of any kind in its file.

  It took some work to get there, and the route is worth knowing because the same wall recurs.
  The proof originally needed four `backward.isDefEq.respectTransparency false` scopes, whose
  root cause was Tag 08BQ's skyscraper API: `OXModule.skyscraperPOM` is built on a `dite` and
  lives over a ring presheaf spelled differently from Mathlib's, so every comparison failed the
  `implicit`-transparency check. All four are now gone, by adding an `eqToHom`-free section API
  to `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/FlatModuleSheavesAndStalks.lean` —
  `OXModule.skyscraperPOMPresheafIso`,
  `OXModule.skyscraperPOMPushforwardIso` and `OXModule.skyscraperPOM_presheaf_smul` — and
  deleting the three declarations the options were protecting rather than patching them.

Each hypothesis is universe-monomorphic in the single universe `u` of the ambient schemes,
exactly as the conclusion is; none of them quantifies over a universe the conclusion does not.

**Why the reduction cannot avoid the local ring.** Restricting to an affine open `W = Spec A`
does not help: the hypothesis is that the *local rings* of `X` are Noetherian, which does not
make `A` Noetherian, and the finiteness of `minimalPrimes` used below is a theorem about
Noetherian rings. Passing to `𝒪_{X,x}` is what makes that finiteness available, and it is
`fromSpecStalk` rather than an open immersion, whence the need for flat base change.

**Discreteness rather than a point count.** The source enumerates the points of
`Spec 𝒪_{X,x}` as a closed point together with `x₁, …, xₙ` and then cites
[Stacks, Tag 02O0] for affineness of `{x₁, …, xᵣ}`. Here the open not containing the closed
point is shown to be finite — its points are minimal primes, by `Ring.krullDimLE_one_iff`, and
there are finitely many of those — and `T1`, hence discrete, and Mathlib's instance for a
finite discrete scheme gives affineness directly. No separate form of Tag 02O0 is needed.

## References

* [Stacks Project, Tag 09N8](https://stacks.math.columbia.edu/tag/09N8)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 00FR](https://stacks.math.columbia.edu/tag/00FR)
* [Stacks Project, Tag 02O0](https://stacks.math.columbia.edu/tag/02O0)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace AlgebraicGeometry

/-! ### Vanishing of a sheaf of modules is a condition on stalks -/

/-- **A sheaf of modules on a scheme with vanishing stalks is a zero object.** Vanishing of the
stalks makes the underlying sheaf of abelian groups a zero object, and the forgetful functor
`X.Modules ⥤ TopCat.Presheaf AddCommGrpCat X` is faithful and reflects isomorphisms. -/
theorem isZero_of_forall_isZero_stalk {X : Scheme.{u}} (M : X.Modules)
    (hM : ∀ x : X, IsZero (M.presheaf.stalk x)) : IsZero M := by
  let S : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
  have hF : IsZero S := by
    rwa [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  let z : M ⟶ 0 := (isZero_zero _).from_ M
  let P := Scheme.Modules.toPresheaf X
  have hz : IsIso (P.map z) :=
    isIso_of_source_target_iso_zero (P.map z)
      ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of X))
        AddCommGrpCat).map_isZero hF).isoZero
      (P.map_isZero (isZero_zero _)).isoZero
  have : IsIso z := (isIso_iff_of_reflects_iso z P).mp hz
  exact (isZero_zero _).of_iso (asIso z)

end AlgebraicGeometry
