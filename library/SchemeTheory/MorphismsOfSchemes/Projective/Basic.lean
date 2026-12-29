/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.GradedPieces
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Projective morphisms

A morphism of schemes `f : X ⟶ S` is *projective* when `X` is, as an `S`-scheme, a closed
subscheme of the projective bundle `𝐏(ℰ) = Proj_S(Sym(ℰ))` of some quasi-coherent `𝒪_S`-module
`ℰ` of finite type, and *locally projective* when `S` is covered by opens over which the
restriction of `f` is projective. These are the first and the third of the three conditions the
Stacks project defines in Tag 01W8, following EGA; the second, H-projectivity, is
`AlgebraicGeometry.IsProjectiveMorphism`.

The projective bundle entering the definition is neither a parameter nor an axiomatized
interface: it is the term `DCAG.SymGraded.schemeProjectiveBundle`, the relative homogeneous
spectrum of the sheaf symmetric algebra of `ℰ`, whose quasi-coherence hypothesis is discharged
for a quasi-coherent `ℰ` by `DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent`. So
`𝐏(ℰ)` is a closed term built from `ℰ` and nothing is existentially quantified except `ℰ` and the
closed immersion, which is what the source quantifies over too.

## Main definitions

* `AlgebraicGeometry.IsProjective`: the first condition of Tag 01W8, a closed immersion into a
  projective bundle over the base.
* `AlgebraicGeometry.IsLocallyProjective`: the third condition of Tag 01W8, the first one
  holding over the members of an open covering of the base.

## Why the two non-vacuity statements are here

A definition of projectivity which quantified over an *arbitrary* `S`-scheme carrying some
structure, rather than over the projective bundle itself, would be satisfied by the datum
`𝐏 = X`, `i = 𝟙`, hence by every morphism; the resulting predicate would be vacuous, and every
lemma taking it as a hypothesis would be a theorem about nothing. That degenerate datum is not
available here, because `𝐏(ℰ)` is a term in `ℰ` and the identity of `X` is a morphism
`X ⟶ 𝐏(ℰ)` only when `X` *is* `Proj_S(Sym(ℰ))`.

That argument is recorded as mathematics rather than as prose by the two results above.
`AlgebraicGeometry.isProjective_schemeProjectiveBundleToBase` shows the predicate is inhabited —
the degenerate datum is exactly the legitimate one for the bundle's own projection — and
`AlgebraicGeometry.exists_not_isProjective` shows it is not everywhere true, which is what a
vacuous definition could never give. The second goes through separatedness: the projection of a
projective bundle is separated
(`DCAG.SymGraded.isSeparated_projectiveBundleToBase`, Tag 01OD) and a closed immersion is a
monomorphism, hence separated, so a projective morphism is separated, while the affine line with
its origin doubled is not separated over the affine line
(`DCAG.Examples.exists_flat_finiteType_groupScheme_not_isSeparated`, Tag 06E8).

## Implementation notes

`DCAG.SymGraded.schemeProjectiveBundle` takes the quasi-coherence of the homogeneous pieces of
`Sym(ℰ)` as an explicit argument, so the existential quantifies over it as well. That costs
nothing: it is a `Prop`, so by definitional proof irrelevance any two proofs of it give the same
bundle, and `AlgebraicGeometry.isProjective_of_isClosedImmersion` supplies the canonical one, so
a consumer never has to produce it. The alternative — fixing it to the canonical proof inside
the definition — would need the quasi-coherence instance in scope *before* `ℰ` is introduced,
which an existential cannot provide.

`AlgebraicGeometry.IsLocallyProjective` is stated with the restrictions
`AlgebraicGeometry.morphismRestrict`, which are the morphisms `f⁻¹(U) → U` the source writes,
rather than with base changes along the inclusions of the members of a covering. The two agree,
`f ∣_ U` being the base change of `f` along `U.ι`, but only the first is literally the source's
condition and only the first needs no pullback comparison.

## What is not done

The lemmas *about* projectivity are not proved here, and each is blocked on one missing
comparison rather than on the definition.

* Tag 01W9's second assertion, that an H-projective morphism is projective, needs the
  identification of `ℙⁿ_S` with `𝐏(𝒪_S^{⊕ n + 1})` — Tag 01OE — which would follow from a
  uniqueness statement for the relative homogeneous spectrum, and that is not available.
* Tag 0C4Q for this notion of projectivity, and the implication from
  `AlgebraicGeometry.IsProjective` to `AlgebraicGeometry.IsLocallyProjective`, are **no longer**
  missing. Both need `𝐏(ℰ) ×_S S' ≅ 𝐏(g^* ℰ)`, Tag 01O3, and that is available:
  `AlgebraicGeometry.projectiveBundleBaseChangeComparison` in
  `SchemeTheory.MorphismsOfSchemes.Projective.BaseChange` proves it for this bundle, by
  comparing the two presentations of the projective bundle that the trees carry rather than
  through the chart-level route recorded in
  `StacksFrontier.AlgebraicGeometry.RelativeProjBaseChange.Charts`. The three consequences are
  `AlgebraicGeometry.IsProjective.of_comp` (Tag 0C4Q, unconditional beyond the separatedness of
  `g` the source states), `AlgebraicGeometry.IsProjective.isLocallyProjective`, and stability
  under base change — `AlgebraicGeometry.IsProjective.pullback_fst`, together with
  `AlgebraicGeometry.IsLocallyProjective.pullback_fst` and
  `AlgebraicGeometry.isStableUnderBaseChange_isProjective`, all unconditional, in that same file
  (Tag 02V6).

  The implication to `AlgebraicGeometry.IsLocallyProjective` has a second, independent route
  that does not pass through Tag 01O3 at all:
  `DCAG.LocallyProjectiveHProjective.isProjectiveMorphism_morphismRestrict_of_isProjective` of
  `SchemeTheory.MorphismsOfSchemes.LocallyProjectiveHProjective.Sym` makes a projective morphism
  H-projective over every affine open of the base, and the second clause of Tag 01W9,
  `DCAG.IsProjectiveMorphism.isProjective`, turns that back into projectivity. Tag 01WB —
  `DCAG.LocallyProjectiveHProjective.isLocallyProjective_iff_isLocallyProjectiveMorphism`, in
  that same file — is the resulting equivalence of clause (3) with its H-projective form.
* Tag 0BCL's first assertion, for *this* notion of projectivity, is **no longer** missing: it
  is `AlgebraicGeometry.isProjective_iff_isQuasiProjective_and_isProper` in
  `StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition`, from Tag 07RL
  (`AlgebraicGeometry.IsProjective.isQuasiProjective`), Tag 01WC
  (`AlgebraicGeometry.IsProjective.isProper`), Tag 07RM
  (`DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_qcqs`) and
  Tag 01W6.

The twist `𝒪_{𝐏(ℰ)}(1)` is **not** among the missing pieces: it is
`DCAG.AlgebraicGeometry.ChartCocycleRigidity.symGluedTwistOne`, the glued sheaf
`DCAG.AlgebraicGeometry.ChartTransRelativeProj.gluedTwist` in degree one, whose cocycle
hypothesis `DCAG.AlgebraicGeometry.ChartTransRelativeProj.IsNestedCocycle (Sym ℰ) 1` is
discharged unconditionally for quasi-coherent `ℰ` by
`DCAG.AlgebraicGeometry.ChartCocycleRigidity.isNestedCocycle_one_sym`. Tag 01VM is accordingly
available, as `DCAG.VeryAmpleTwist.IsRelativelyVeryAmple`, stated over the same bundle —
`DCAG.VeryAmpleTwist.schemeProjectiveBundle_eq` records that
`DCAG.SymGraded.schemeProjectiveBundle ℰ _` and the `relativeProj` of
`DCAG.RelativeVeryAmpleTwist.symAlgebra ℰ` are the same term. What remains missing of Tag
01NR is the twist in the *other* degrees and the graded algebra `⨁ₙ 𝒪(n)` with its `ψ`, since
`IsNestedCocycle (Sym ℰ) n` is proved only at `n = 1`: degree-one rigidity is the only rigidity
statement available without
`DCAG.AlgebraicGeometry.ChartCocycleRigidity.IsLegMultiplicative` for Tag 01NO's comparison.

Properness of `𝐏(ℰ) ⟶ S` is not drawn here for this bundle. It is proved in
`library/SchemeTheory/ConstructionsOfSchemes/ProjectiveBundle/SectionRings.lean` for a relative
homogeneous
spectrum whose affine section rings are of finite type over their degree-zero parts, but that is
stated for `DCAG.RelativeProj.Situation`, a different presentation of the same construction.
The comparison of the two presentations is no longer missing —
`AlgebraicGeometry.projectiveBundlePresentationsAgree` is proved in
`SchemeTheory.MorphismsOfSchemes.Projective.BaseChange` — so what remains is to transport
the properness statement along it, which no result here does.

## References

* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01OD](https://stacks.math.columbia.edu/tag/01OD)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 06E8](https://stacks.math.columbia.edu/tag/06E8)
-/

@[expose] public section

open CategoryTheory
open DCAG.SymGraded

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- **Stacks Project, Tag 01W8, first condition.** A morphism `f : X ⟶ S` is *projective* if
`X` is isomorphic, as a scheme over `S`, to a closed subscheme of the projective bundle
`𝐏(ℰ) = Proj_S(Sym(ℰ))` of some quasi-coherent `𝒪_S`-module `ℰ` of finite type — equivalently,
if there is a closed immersion `i : X ⟶ 𝐏(ℰ)` with `i` followed by the projection equal to
`f`. -/
@[stacks 01W8 "projective", ega "II 5.5.2"]
def IsProjective (f : X ⟶ S) : Prop :=
  ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
      (hqc : IsQuasicoherentPieces E) (i : X ⟶ (schemeProjectiveBundle E hqc).scheme),
    IsClosedImmersion i ∧ i ≫ (schemeProjectiveBundle E hqc).toBase = f

/-- A closed immersion into the projective bundle of a quasi-coherent module of finite type,
over the base, exhibits its target's projection as a projective morphism. This is the way to
produce a `AlgebraicGeometry.IsProjective`: the quasi-coherence of the homogeneous pieces of
`Sym(ℰ)` is supplied here, from `DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent`, so
no consumer has to name it. -/
theorem isProjective_of_isClosedImmersion (E : S.Modules) [E.IsQuasicoherent] [E.IsFiniteType]
    (i : X ⟶ (schemeProjectiveBundle E (isQuasicoherentPieces_of_isQuasicoherent E)).scheme)
    [IsClosedImmersion i] {f : X ⟶ S}
    (hf : i ≫ (schemeProjectiveBundle E
      (isQuasicoherentPieces_of_isQuasicoherent E)).toBase = f) :
    IsProjective f :=
  ⟨E, ‹E.IsQuasicoherent›, ‹E.IsFiniteType›, isQuasicoherentPieces_of_isQuasicoherent E, i,
    ‹IsClosedImmersion i›, hf⟩

/-- **Stacks Project, Tag 01W8, third condition.** A morphism `f : X ⟶ S` is *locally
projective* if the base is covered by opens over each of which the restriction of `f` is
projective. -/
@[stacks 01W8 "locally projective"]
def IsLocallyProjective (f : X ⟶ S) : Prop :=
  ∃ (ι : Type u) (U : ι → S.Opens), (⨆ i, U i) = ⊤ ∧ ∀ i, IsProjective (f ∣_ U i)

end AlgebraicGeometry

end
