/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedProperCohomology/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.FiniteType
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.CoherentAdicSystem.Equivalence
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.CohomologyOfSchemes.RelativeAmpleTwistVanishing.Basic

/-!
# Cohomology of a graded module over a graded algebra, along a proper morphism

[Stacks, Tag 0897] says: let `A` be a Noetherian ring, `B` a finitely generated graded
`A`-algebra, `f : X ⟶ Spec A` a proper morphism, and set `𝓑 = f^* B̃`. Let `F` be a
quasi-coherent graded `𝓑`-module of finite type. Then

1. for every `p ≥ 0` the graded `B`-module `H^p(X, F) = ⨁ₙ H^p(X, Fₙ)` is a finite
   `B`-module, and
2. if `L` is an ample invertible `𝒪_X`-module there is a `d₀` with
   `H^p(X, F ⊗ L^{⊗d}) = 0` for all `p > 0` and all `d ≥ d₀` — one `d₀` serving every
   degree `p` **and** every graded degree `n` at once.

Both parts are proved in the source by the *same* base change. Put
`X' = Spec(B) ×_{Spec(A)} X`, with its two projections `π : X' ⟶ X` and `f' : X' ⟶ Spec B`.
Then `f'` is proper ([Stacks, Tag 01W4]), `B` is Noetherian (Hilbert basis), `X'` is the
relative spectrum of `𝓑` over `X` ([Stacks, Tag 01LX]) so `π` is affine, and `F`
corresponds to a single coherent `𝒪_{X'}`-module `F'` with `π_* F' = F`
([Stacks, Tag 01SB] and [Stacks, Tag 01XZ]). Because `π` is affine,
`H^p(X, F) = H^p(X', F')` by [Stacks, Tag 089W], and part (1) is [Stacks, Tag 02O6] for
`f'`; with `L' = π^* L`, ample by [Stacks, Tag 0892], the projection formula
([Stacks, Tag 01E8]) gives `π_*(F' ⊗ L') = F ⊗ L` and part (2) is [Stacks, Tag 02O1]
for `f'`.

**This file carries the vocabulary of both parts and the implication that reads off part (2)
from that base change, with the base change itself as named binders**, so `X'`, `f'`, `F'` and
`L'` are binders and the comparison with the cohomology upstairs is an argument. The whole tag,
both parts at exactly the source's hypotheses, is
`moduleFinite_gradedCohomologySum_and_exists_isZero_pieceTwistCohomology` in
`StacksFrontier.AlgebraicGeometry.GradedProperCohomology.FiniteGradedCohomology`, which constructs
the base change and carries the registration of Tag 0897.

*Do not read that as a claim that the ingredients are absent from the library* — an earlier
version of this note said that none of [Stacks, Tag 01LX], [Stacks, Tag 01SB] or
[Stacks, Tag 01W4] was available, and that is false. All three are:

* [Stacks, Tag 01LX], the relative spectrum of a quasi-coherent algebra sheaf with its affine
  structure morphism and `π_* 𝒪 ≅ 𝒜`, is
  `DCAG.AffineAlgebraEquivalence.relativeSpec`, `relativeSpecToBase`,
  `isAffineHom_relativeSpecToBase` and `pushforwardAlgebraIso`, repackaged over the base as
  `DCAG.AlgebraicGeometry.FiniteTypeDominating.relativeSpecOver` and `relativeSpecOverIso`;
  its base change `Spec_S(𝒜) ×_S T ≅ Spec_T(g^* 𝒜)` is
  `DCAG.AffineAlgebraEquivalence.relativeSpecBaseChangeIso`. For the Rees algebra of
  `ℐ = I · 𝒪_X` the relative spectrum is built in
  `SchemeTheory.CohomologyOfSchemes.CohomologyGradedReesBaseChange` as
  `DCAG.Cohomology.FormalFunctions.reesRelativeSpec`.
* [Stacks, Tag 01SB], the equivalence between quasi-coherent `𝒪_{X'}`-modules and
  quasi-coherent `π_* 𝒪_{X'}`-modules for an affine `π`, is
  `DCAG.AlgebraicGeometry.AffineQcohUnit.isEquivalence_affineQuasicoherentPushforward`.
* [Stacks, Tag 01W4], properness under base change, is Mathlib's
  `AlgebraicGeometry.IsProper.isStableUnderBaseChange`, with the two pullback legs available as
  instances.

The single module `F'` on `X' = Spec_X(𝓑)` attached to the graded module `F`, and the
comparison of its cohomology with that of the pieces of `F`, are constructed in this tree
(`GradedQcohAlgebra.baseChangeModule` and
`GradedQcohAlgebra.isZero_pieceTwist_of_isZero_baseChangeTwist`); they are used by
`StacksFrontier.AlgebraicGeometry.GradedProperCohomology.FiniteGradedCohomology`, not here.

The base-change form of part (1) is `moduleFinite_gradedCohomologySum` in
`SchemeTheory.CohomologyOfSchemes.GradedProperCohomology.ProperCohomologyFiniteness`. Neither
form takes the cohomological content as an argument:

* part (1) uses [Stacks, Tag 02O6] — the finiteness of `H^i(X, F)` over a Noetherian ring for
  a proper morphism — which is stated here as the proposition `ProperCohomologyIsFinite`, exactly as
  the source
  states that tag (over a ring, not over an affine scheme), and *proved* as
  `properCohomologyIsFinite` in
  `SchemeTheory.CohomologyOfSchemes.GradedProperCohomology.ProperCohomologyFiniteness`;
* part (2) uses [Stacks, Tag 02O1], which *is* carried, as
  `exists_isZero_rightDerivedPlus_pushforward_tensorPowModule` in the namespace
  `DCAG.AlgebraicGeometry.RelativeAmpleTwistVanishing`,
  whose single hypothesis `VanishingOverAffineBase` is the theorem
  `DCAG.AlgebraicGeometry.AmpleTwistAcyclicity.vanishingOverAffineBase`; and it uses
  [Stacks, Tag 01XK], which is carried unconditionally, to turn the vanishing of
  `R^p f'_* (F' ⊗ L'^{⊗d})` into the vanishing of `H^p(X', F' ⊗ L'^{⊗d})`. Ampleness of
  `L' = π^* L` is not assumed either: it is derived from the source's own ampleness of `L` by
  [Stacks, Tag 0892] part (2) for the affine `π` and [Stacks, Tag 01VK] for the affine base.
  So the only argument part (2) adds beyond the base change is `VanishingOverAffineBase`,
  which is [Stacks, Tag 02O1]'s own and is proved.

The vocabulary is the library's throughout and nothing is defined in parallel: graded
algebras and graded modules on a scheme are `SheafOfModules.GradedAlgebra` and
`SheafOfModules.GradedModule` ([Stacks, Tag 0FQW] and [Stacks, Tag 0FQZ]), finite type for a
graded module in part (2) is `DCAG.Coherent.IsFiniteTypeOnAffine` — the very predicate
[Stacks, Tag 087Z] (`DCAG.Coherent.finiteTypeAssociatedGradedData`) produces — and the
twists are `DCAG.RelativeVeryAmple.tensorModules` of `DCAG.Ample.tensorPowModule`.

## Main definitions

* `cohomologyOf X p N` is `H^p(X, N)` as a module over `Γ(X, ⊤)`.
* `specAlgebraRingHom R g` is the ring map `R →+* Γ(Y, ⊤)` attached to `g : Y ⟶ Spec R`,
  through which `H^p(Y, −)` is a module over the base ring.
* `ProperCohomologyIsFinite` is [Stacks, Tag 02O6] as a proposition.
* `pieceModule F n` is the degree-`n` homogeneous piece `Fₙ` read as an `𝒪_X`-module, and
  `pieceTwist F L n d` is its twist `Fₙ ⊗ L^{⊗d}`.
* `gradedCohomologySum F p` is the graded cohomology `⨁ₙ H^p(X, Fₙ)` of [Stacks, Tag 0897]
  part (1).

## Implementation notes

The graded `B`-module structure on `⨁ₙ H^p(X, Fₙ)` is an instance binder of part (1) rather
than a construction: it is the action induced by the graded action of `𝓑` on `F`, which
exists only once `𝓑` is known to be `f^* B̃`, and that identification is precisely what the
base change supplies. The hypothesis `cmp` pins that action down to the extent the source's
proof does — it makes the comparison with `H^p(X', F')` `B`-linear — and nothing weaker than
a `B`-linear comparison could carry finiteness across.

The source's own hypotheses are all kept, so that the statements are the tag's: `A`
Noetherian, `B` a finitely generated graded `A`-algebra, `f` proper, the pieces of `F`
quasi-coherent and `F` of finite type. Two of them are inert in these particular
implications and are named `_hqc` and `_hft` for that reason: quasi-coherence and finite
type of `F` enter the source's argument only in producing `F'` and its coherence, which here
are binders. `f` and its properness are likewise used only through the base change. They are
retained because dropping them would state something other than [Stacks, Tag 0897].

Cohomology is `Functor.rightDerived` of `DCAG.Cohomology.AffineBase.moduleGlobalSections`,
the `ℕ`-indexed spelling used by the neighbouring chapter-30 and formal-geometry modules;
[Stacks, Tag 01XK] and [Stacks, Tag 02O1] are both stated with `rightDerivedPlus` over `ℤ`,
and `DCAG.DerivedIndexing.rightDerivedIso` passes between the two.

## References

* [Stacks Project, Tag 0897](https://stacks.math.columbia.edu/tag/0897)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample DCAG.RelativeVeryAmple
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.GradedProperCohomology

attribute [local instance] HasDerivedCategory.standard

/-! ### Cohomology, and the base ring it is a module over -/

/-- `H^p(X, N)` for an `𝒪_X`-module `N`, as a module over the ring `Γ(X, ⊤)` of global
functions. -/
abbrev cohomologyOf (X : Scheme.{u}) (p : ℕ) (N : X.Modules) : ModuleCat.{u} Γ(X, ⊤) :=
  ((DCAG.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).obj N

/-- The ring homomorphism `R →+* Γ(Y, ⊤)` attached to a morphism `g : Y ⟶ Spec R`: the
global functions of `Spec R` identified with `R`, pushed forward along `g`. Restriction of
scalars along it is how `H^p(Y, −)` is read as a module over the base ring. -/
abbrev specAlgebraRingHom (R : Type u) [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) : R →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom

/-- **[Stacks, Tag 02O6]** as a proposition, in the shape the source states it: for a proper
morphism `g : Y ⟶ Spec R` with `R` Noetherian and a coherent `𝒪_Y`-module `G`, the
cohomology `H^i(Y, G)` is a finite `R`-module in every degree.

It is proved as `DCAG.AlgebraicGeometry.GradedProperCohomology.properCohomologyIsFinite`. The
equivalent
scheme-indexed shape is the hypothesis `h02O6` of
`DCAG.AlgebraicGeometry.TopDegreeFiniteType.isFiniteType_rightDerived_of_moduleFinite_cohomology`;
the ring-indexed shape is used here because the conclusion of [Stacks, Tag 0897] part (1) is
finiteness over the ring `B` itself. -/
def ProperCohomologyIsFinite : Prop :=
  ∀ (R : Type u) [CommRing R], IsNoetherianRing R →
    ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of R)), IsProper g →
      ∀ G : Y.Modules, _root_.SheafOfModules.IsCoherent G → ∀ i : ℕ,
        Module.Finite R
          ↥((ModuleCat.restrictScalars (specAlgebraRingHom R g)).obj (cohomologyOf Y i G))

/-! ### The homogeneous pieces of a graded module, and their twists -/

variable {X : Scheme.{u}}
  {𝓑 : _root_.SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf}

/-- The degree-`n` homogeneous piece `Fₙ` of a graded module, read as an `𝒪_X`-module. -/
abbrev pieceModule (F : _root_.SheafOfModules.GradedModule 𝓑) (n : ℤ) : X.Modules :=
  F.piece n

/-- The graded cohomology `H^p(X, F) = ⨁ₙ H^p(X, Fₙ)` of a graded module: the object whose
finiteness is [Stacks, Tag 0897] part (1). -/
abbrev gradedCohomologySum (F : _root_.SheafOfModules.GradedModule 𝓑) (p : ℕ) : Type u :=
  DirectSum ℤ fun n : ℤ => ↥(cohomologyOf X p (pieceModule F n))

end DCAG.AlgebraicGeometry.GradedProperCohomology

end
