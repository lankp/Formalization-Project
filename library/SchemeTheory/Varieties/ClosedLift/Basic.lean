/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedLift/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Towards Stacks 09NY: lifting an invertible module across a closed immersion

Stacks Tag 09NY (Varieties, Lemma 33.38.11) asserts the following. Let `i : Z ⟶ X` be a closed
immersion of schemes, let the underlying space of `X` be Noetherian of dimension at most one.
Then every invertible `𝒪_Z`-module is the pullback along `i` of an invertible `𝒪_X`-module, that
is, `Pic X ⟶ Pic Z` is surjective.

This file isolates the statement as a predicate on the morphism, and proves the cases of it that
hold with no hypothesis on `X` at all, together with the one structural reduction the eventual
proof will want: the predicate is stable under composition, so a closed immersion may be factored.
No `stacks` attribute is attached, and the module docstring says exactly why.

## Main definitions

* `DCAG.AlgebraicGeometry.InvertibleClosedLift.LiftsInvertibleModules`: the conclusion of Tag 09NY
  for a
  fixed morphism of schemes `i : Z ⟶ X` — every invertible `𝒪_Z`-module is isomorphic to the
  pullback of an invertible `𝒪_X`-module. The dimension and Noetherian hypotheses of the tag are
  deliberately *not* part of it: they are hypotheses under which the predicate is to be proved,
  and separating them is what makes the results below stateable.

## Main results

* `DCAG.AlgebraicGeometry.InvertibleClosedLift.isInvertible_modulePullback`: Tag 0B8L at the
  spelling this
  file uses, namely `RingedSpaceModuleAdjunction.modulePullback` and the invertibility class
  `AlgebraicGeometry.SheafOfModules.IsInvertible`.
* `DCAG.AlgebraicGeometry.InvertibleClosedLift.LiftsInvertibleModules.comp`: the conclusion of Tag
  09NY is
  stable under composition of morphisms. A closed immersion `Z ⟶ X` which factors as a chain of
  closed immersions can therefore be handled one step at a time, which is how the cohomological
  proof proceeds (it filters by the powers of the kernel ideal).

## What is missing

The source proof is cohomological and uses three inputs, none of which is available here. From
the short exact sequence of sheaves of *abelian groups* on `X`

    0 ⟶ (1 + ℐ) ∩ 𝒪_X^* ⟶ 𝒪_X^* ⟶ i_* 𝒪_Z^* ⟶ 0,

with `ℐ` the ideal sheaf of `Z`, one takes the long exact sequence in cohomology; the dimension
bound gives `H²(X, ℱ) = 0` for every abelian sheaf `ℱ` (Cohomology, Proposition 20.20.7, Tag
02UZ), hence `H¹(X, 𝒪_X^*) ⟶ H¹(X, i_* 𝒪_Z^*)` is onto; then `H¹(X, i_* 𝒪_Z^*) = H¹(Z, 𝒪_Z^*)`
(Cohomology, Lemma 20.20.1, Tag 02UV) and `Pic = H¹` of the sheaf of units (Cohomology, Lemma
20.6.1, Tag 09NU) finish it.

What is present, and what is not:

* the sheaf of units of a ringed space as a sheaf of abelian groups **is** present, as
  `DCAG.Cohomology.Generators.unitsSheaf`, with its group law;
* cohomology of abelian sheaves on a space **is** present, as
  `DCAG.Cohomology.AbelianSheaf.cohomologyOver` and
  `DCAG.CohomologyVanishing.abelianSheafCohomology`, bridged to Mathlib's site-level
  `CategoryTheory.Sheaf.H` by `DCAG.Cohomology.SpectralLimit.cohomologyIsoRightDerivedSections`;
* the **long exact sequence** for a short exact sequence of abelian sheaves is present, as the
  δ-functor `DCAG.Cohomology.NativeAbelian.cohomologyDeltaFunctor`;
* Tag 02UZ, the vanishing of `Hⁿ` above the dimension of a Noetherian space, is **absent**: no
  declaration in either tree relates the cohomology of an abelian sheaf to
  `topologicalKrullDim`, and the only unconditional higher vanishing is for profinite spaces
  (`DCAG.CohomologyVanishing.isZero_abelianSheafCohomology_of_isProfiniteStacks`). This is the
  genuine wall, and it is a theorem of Grothendieck, not a bridge;
* Tag 02UV, `Hᵖ(X, i_* ℱ) ≅ Hᵖ(Z, ℱ)` for a closed immersion, is **absent**, but all of its
  inputs are present — exactness of `i_*` on abelian sheaves
  (`DCAG.ClosedImmersion.exactFunctor_closedInclusionPushforward`, Tag 01AX), preservation of
  injectives (`DCAG.Cohomology.Leray.preservesInjectiveObjects_sheafPushforward`) and the
  comparison map itself (`DCAG.Cohomology.LerayLowDegree.abelianEdgeMap`). Only the assertion
  that the comparison is an isomorphism is unwritten;
* Tag 09NU, `Pic = H¹(𝒪^*)`, is **absent as a bijection**, but both halves of the correspondence
  it rests on are present: `DCAG.Cohomology.SheafTorsor.torsorClassEquivSheafCohomologyOne`
  (Tag 02FQ) identifies torsor classes with `H¹`, and
  `DCAG.Cohomology.Generators.generatorTorsor` /
  `DCAG.Cohomology.Generators.torsorAssociatedSheafOfModules` pass between rank-one locally
  free modules and `𝒪^*`-torsors. See the implementation notes for a correction to what those
  files say about their own hypotheses;
* the short exact sequence of unit sheaves itself is **absent**: nothing constructs the subsheaf
  `(1 + ℐ) ∩ 𝒪_X^*`.

So Tag 09NY is two theorems away, not one, and the harder of the two (02UZ) is independent of
everything in this file.

## Implementation notes

**No sheaf is transported.** Moving a module sheaf along a
morphism is the step this neighbourhood is dangerous at. It is not performed here by hand: the
three facts about `RingedSpaceModuleAdjunction.modulePullback` that these proofs need are already
available at exactly this spelling, so nothing is transported and no `eqToHom` occurs in this file.
They are `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso` (`f^* 𝒪_Y ≅ 𝒪_X`),
`DCAG.PullbackPseudofunctor.modulePullbackIdIso` and
`DCAG.PullbackPseudofunctor.modulePullbackCompIso`. The one discipline that is observed is the
one the spelling forces: `AlgebraicGeometry.SheafOfModules.IsInvertible` is stated over
`X.presheaf` together with a *proof* that the composite with `forget₂ CommRingCat RingCat` is a
sheaf, and instance search does not see through `AlgebraicGeometry.Scheme.ringCatSheaf` to find
it — `inferInstance` fails on the invertibility of `SheafOfModules.unit` while the
explicitly-applied `AlgebraicGeometry.SheafOfModules.isInvertible_unit` succeeds. So every
invertibility hypothesis below is an **ordinary explicit argument**, never an instance binder,
and every use of an invertibility result passes its arguments explicitly.

**A correction to Tag 09NU's own files, which bears directly on the route.**
The formalization of Tag 09NU's generators records in its header that deducing
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L 1` from invertibility "is exactly
clause 2 of Tag 0B8M, which nothing in this development concludes", and that the converse
"`isInvertible_of_isFiniteLocallyFreeOfRank_one` … is not in the development either". Both
clauses are false on this revision: clause 2 is
`DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme` and clause 1 is
`DCAG.SheafDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one`, whose own docstring reads
"**Clause 1 of Stacks Tag 0B8M.** … No descent hypothesis is needed". So the Tag 09NU files'
hypothesis `IsFiniteLocallyFreeOfRank L 1` and Tag 09NU's own hypothesis `IsInvertible` are
already interchangeable for a scheme, and the stated reason for withholding a Tag 09NU attribute
there no longer applies. That is a composition, not a theorem, and it is not performed in this
file — it edits two files this directory does not own.

## References

* [Stacks Project, Tag 09NY](https://stacks.math.columbia.edu/tag/09NY)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.InvertibleClosedLift

/-! ### The conclusion of Tag 09NY, as a predicate on the morphism -/

/-- **The conclusion of Stacks Tag 09NY for a fixed morphism of schemes `i : Z ⟶ X`**: every
invertible `𝒪_Z`-module is isomorphic to the pullback along `i` of an invertible `𝒪_X`-module.

This is the tag's statement with its hypotheses on `X` removed, so that the cases and reductions
below can be stated. Tag 09NY asserts `LiftsInvertibleModules i` whenever `i` is a closed
immersion, the space of `X` is Noetherian and `topologicalKrullDim X ≤ 1`.

The invertibility predicate is `AlgebraicGeometry.SheafOfModules.IsInvertible`, one of the two
classes in this repository carrying Tag 01CS, and the pullback is
`RingedSpaceModuleAdjunction.modulePullback`; both are the spellings the Tag 09NY statement uses.
Invertibility appears as an ordinary argument rather than an instance binder, for the reason
given in the module docstring. -/
def LiftsInvertibleModules {X Z : Scheme.{u}} (i : Z ⟶ X) : Prop :=
  ∀ L : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace),
    _root_.AlgebraicGeometry.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L →
      ∃ M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace),
        _root_.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M ∧
          Nonempty ((modulePullback i.toLRSHom.toShHom).obj M ≅ L)

/-! ### Tag 0B8L at this spelling -/

/-- **Stacks Tag 0B8L at the spelling Tag 09NY is stated in.** The pullback of an invertible
`𝒪_X`-module along a morphism of schemes is invertible, for
`RingedSpaceModuleAdjunction.modulePullback` and the class
`AlgebraicGeometry.SheafOfModules.IsInvertible`.

This is `DCAG.InvertiblePullback.isInvertible_pullback'` with its instance argument supplied
explicitly; the explicitness is what makes it usable here, since instance search does not cross
`AlgebraicGeometry.Scheme.ringCatSheaf`. -/
theorem isInvertible_modulePullback {X Z : Scheme.{u}} (i : Z ⟶ X)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : _root_.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M) :
    _root_.AlgebraicGeometry.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((modulePullback i.toLRSHom.toShHom).obj M) :=
  @DCAG.InvertiblePullback.isInvertible_pullback' _ _ i.toLRSHom.toShHom M hM

/-! ### The conclusion of Tag 09NY is stable under composition -/

/-- **The conclusion of Stacks Tag 09NY is stable under composition.** If every invertible module
on `Z` is the pullback of an invertible module on `X`, and every invertible module on `W` is the
pullback of an invertible module on `Z`, then every invertible module on `W` is the pullback of an
invertible module on `X`.

This is the reduction step that lets a closed immersion be factored: the cohomological proof of
Tag 09NY runs through the powers of the kernel ideal, i.e. through a chain of closed immersions,
and this is the statement that composing the chain's conclusions gives the tag's conclusion. The
isomorphism is pseudofunctoriality of the module pullback,
`DCAG.PullbackPseudofunctor.modulePullbackCompIso`, and the invertibility of the intermediate
witness is Tag 0B8L. -/
theorem LiftsInvertibleModules.comp {X Z W : Scheme.{u}} (i : Z ⟶ X) (j : W ⟶ Z)
    (hi : LiftsInvertibleModules i) (hj : LiftsInvertibleModules j) :
    LiftsInvertibleModules (j ≫ i) := by
  intro L hL
  obtain ⟨N, hN, ⟨eN⟩⟩ := hj L hL
  obtain ⟨M, hM, ⟨eM⟩⟩ := hi N hN
  refine ⟨M, hM, ⟨?_⟩⟩
  have hcomp : (j ≫ i).toLRSHom.toShHom =
      j.toLRSHom.toShHom ≫ i.toLRSHom.toShHom := rfl
  rw [hcomp]
  exact (DCAG.PullbackPseudofunctor.modulePullbackCompIso
      i.toLRSHom.toShHom j.toLRSHom.toShHom).app M ≪≫
    (modulePullback j.toLRSHom.toShHom).mapIso eM ≪≫ eN

end DCAG.AlgebraicGeometry.InvertibleClosedLift

end
