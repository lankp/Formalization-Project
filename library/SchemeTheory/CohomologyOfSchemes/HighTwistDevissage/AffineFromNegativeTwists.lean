/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HighTwistDevissage/AffineFromNegativeTwists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending
public import Mathlib.CategoryTheory.Limits.Presentation
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Cohomology
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives

/-!
# Affineness from the vanishing of the cohomology of negative ample twists

[Stacks, Tag 0EBD] says that a scheme `X` carrying an ample invertible module `L` is affine as
soon as `Hᵖ(X, L^{⊗ -n}) = 0` for all `p > 0` and all `n ≥ n₀`.

The source proves it in two halves. The first is the *claim*: positive-degree cohomology vanishes
on every quasi-coherent module, not only on the negative twists. The second is Serre's
cohomological criterion for affineness ([Stacks, Tag 01XF]), which turns the claim into
affineness. The claim itself is a descending induction on the degree, started from the vanishing
above the size of a finite affine cover ([Stacks, Tag 01XI]) and stepped, *at a module of finite
type*, by the short exact sequence `0 → F' → ⊕ⱼ L^{⊗ -dⱼ} → F → 0` that global generation after
an ample twist produces ([Stacks, Tag 01Q3], clause (8); quasi-coherence of the kernel `F'` is
Schemes, Lemma 26.24.1, formalized as
`DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel` — and **not** 01PG). A module of
infinite type is brought into range not by that sequence but by a colimit argument on cohomology:
[Stacks, Tag 01PG] writes it as the directed colimit of
its finite-type quasi-coherent submodules and Cohomology, Lemma 20.19.1 commutes cohomology with
that colimit.

This file performs the descending induction and nothing else: the four inputs just named are
hypotheses, since none of 01XF, 01XI, 01Q3 and 01PG is formalized at this pin (none of the four
carries an attribute in the library). What is
*proved* here is the implication from those four plus the tag's own vanishing hypothesis to
affineness, together with the step that the tag's hypothesis — about a single twist — suffices for
the finite direct sum of twists appearing in the sequence.

## Main results

* `DCAG.HighTwistDevissage.additive_hfunctor`: the cohomology functors of a scheme over an open
  are additive.

## Implementation notes

**The vocabulary.** The statement of this tag is phrased against names that do not exist in the
library (Tag 01PS's `IsAmple`, Tag 01CU's `tensorPower`, Tag 01CS's `IsInvertible`). They are
folded onto `DCAG.Ample.IsAmple`, `DCAG.Ample.tensorPowModule` and
`DCAG.Ample.IsInvertibleModule` respectively, which are the library's Tag 01PS, Tag 01CU and
Tag 01CS for a scheme and which carry the tag attributes. `DCAG.Ample.tensorPowModule` is
`DCAG.TensorPowers.tensorPow` of the scheme's structure presheaf by definition, so no bridge is
needed.

**Why the four inputs are hypotheses rather than open goals.** Each is the statement of a tag of
Chapter 28 or 30 not yet proved in this library, and each is stated here in the weakest form this
proof uses: 01XI only as the existence of *some* vanishing bound `e`, with no reference to a
cover; 01Q3 clause (8) only as the existence of a short exact sequence of the stated shape, with
no reference to global generation; and 01PG together with Cohomology, Lemma 20.19.1 only as the
existence, in each positive degree, of a presentation of `Hᵖ(X, F)` as a colimit of the `Hᵖ` of
finite-type quasi-coherent modules. Any instance of the source's lemmas supplies them.

**The finite-type hypothesis on `hgen` is not optional: without it this file would be vacuous.**
Without it, `hgen` would demand the dévissage sequence for *every* quasi-coherent `F`, which is
the false clause (8) rather than the source's: on a nonempty scheme no module of infinite type is
a quotient of a finite direct sum of invertible modules, so `hgen` would have **no instances** and
both
theorems below would be unusable. The witness is `F = ∐_{i : I} 𝒪_X` for a countably infinite
`I : Type u`, quasi-coherent by
`DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_sigma`; `S.ShortExact` makes
`S.g : S.X₂ ⟶ F` an epimorphism, epimorphisms of sheaves of modules are surjective on stalks, the
stalk functor commutes with the colimit ([Stacks, Tag 01AH]) and the stalks of an invertible
module are free of rank one, so an epimorphism from a sum of `r` invertibles would give a
surjection `𝒪_{X,x}^r → 𝒪_{X,x}^{(ℕ)}`, which tensoring with the residue field at `x` turns into
a surjection of a finite-dimensional vector space onto an infinite-dimensional one. (That
refutation is an argument, not a Lean proof; the module documentation of
`library/SchemeTheory/PropertiesOfSchemes/AmpleGlobalGeneration/Basic.lean`, where it is discussed,
records which of its pieces are missing from the repository.) `hgen` carries
`SheafOfModules.IsFiniteType`, which is the hypothesis the source's clause (8) carries;
`DCAG.AmpleGlobalGeneration.IsQuotientOfNegativeTwists X L`, applied at `n₀`, then has exactly
the type of `hgen`, with no bridging lemma and no reassociation.

**Where the colimit reduction goes, and why it cannot be folded into `hgen`.** With `hgen`
restricted to finite-type modules, the dévissage sequence no longer exists for the general
quasi-coherent module the induction must descend over — and it must descend over all of them,
since the first term of the sequence, the kernel of a surjection onto a finite-type module, is
quasi-coherent and nothing more. Restoring the generality inside `hgen` reproduces the false
hypothesis instead of the source's argument. The reduction therefore enters as the separate input
`hcolim` and is consumed by the two-class engine
`DCAG.DevissageColimit.isZero_hgroup_of_descending_devissage_of_reduction`, whose dévissage
hypothesis is asked only of the finite-type modules while its conclusion is about all
quasi-coherent ones. `DCAG.DevissageColimit.isZero_obj_of_colimitPresentation` turns `hcolim`
into the engine's reduction hypothesis; it is proved, not assumed, and needs no filteredness of
the index category even though 01PG supplies it.

**Where the tag's own hypothesis is used.** Exactly once, in
`isZero_hgroup_directSum_tensorPowModule`, to see that the middle term of the dévissage sequence
is acyclic in positive degrees. It is load-bearing in the sense that dropping it leaves the
remaining hypotheses satisfiable by assuming the claim outright. That observation does *not*
establish that the reduction performed here is not a weakening of the tag: without the
finite-type hypothesis the reduction would be vacuous for the independent reason described
above, whatever `hvan` is. Nothing
below shows the four inputs jointly satisfiable, so the reduction's content is still exactly the
implication it states.

**The direct sum is a bicone, not `∐`.** The middle term is required to be the vertex of a
bilimit bicone over the family of twists, which is Mathlib's instance-free way of saying that an
object *is* their finite direct sum. Writing `∐` instead makes the statement unusable: see the
implementation notes of
`library/SchemeTheory/ConstructionsOfSchemes/HighTwistDevissage/FiniteSum.lean`, where that failure
is
documented. A consumer holding `S.X₂ ≅ ∐ fun j => …` supplies the bicone with
`CategoryTheory.Limits.biproduct.bicone`, `CategoryTheory.Limits.biproduct.isBilimit` and
`CategoryTheory.Limits.biproduct.isoCoproduct`.

**`SheafOfModules.IsFiniteType` is used with its universe pinned to the module universe**, as in
`DCAG.AmpleGlobalGeneration.IsQuotientOfNegativeTwists`: the class quantifies the index universe
of its local generators existentially, so an unpinned `F.IsFiniteType` leaves a universe
metavariable.

**The instance hypotheses.** `HasSheafify` and `WEqualsLocallyBijective` for the site of opens of
a scheme are installed as local instances exactly as in
`library/SchemeTheory/PropertiesOfSchemes/Ample/Defs.lean`; `EnoughInjectives` comes from
Grothendieck
abelianness, as in the statements of Tags 0B5Q and 01YS; the two `HasDerivedCategory` instances are
`HasDerivedCategory.standard`, installed locally, and are what the long exact cohomology sequence
of `DCAG.CohomologyVanishing.isCohomologyDeltaFunctor_rightDerived` is built from.

**Additivity of `Hᵖ(X, -)`.** Mathlib has no `Additive` instance for
`CategoryTheory.Functor.rightDerived`; it is read off the `additive` field of the right derived
δ-functor, whose degree-`n` part is `(secF R U).rightDerived n` by `rfl`
(`DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives_functor`).

No tag attribute is attached: 0EBD's statement is not proved here, only reduced, and attaching the
tag would report the tag as formalized.

## References

* [Stacks Project, Tag 0EBD](https://stacks.math.columbia.edu/tag/0EBD)
* [Stacks Project, Tag 01XF](https://stacks.math.columbia.edu/tag/01XF)
* [Stacks Project, Tag 01XI](https://stacks.math.columbia.edu/tag/01XI)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.HighTwistDevissage

attribute [local instance] _root_.HasDerivedCategory.standard

-- Seated from `OpensSheafificationInstances`, not restated: sheafification for the site of
-- opens of a scheme, and its weak equivalences.
attribute [local instance]
  DCAG.OpensSheafification.hasSheafifyOpens
  DCAG.OpensSheafification.wEqualsLocallyBijectiveOpens

variable (X : Scheme.{u})

/-- The cohomology functors of a scheme over an open are additive. Read off the `additive` field
of the right derived δ-functor of sections, whose degree-`n` part is the degree-`n` right derived
functor of sections on the nose. -/
theorem additive_hfunctor (U : X.Opens) (n : ℕ) : (Hfunctor X.ringCatSheaf U n).Additive :=
  (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (secF X.ringCatSheaf U)).additive n

end DCAG.HighTwistDevissage

end
