/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeFiniteType/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Topology.KrullDimension
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.Varieties.Defs.Fibre
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite type of the top higher direct image

Let `f : X ⟶ Y` be a proper morphism all of whose fibres have dimension at most `d`, and let `F`
be a quasi-coherent `𝒪_X`-module of finite type. [Stacks, Tag 0EX4] asserts that `R ᵈ f_* F` is
quasi-coherent of finite type. The quasi-coherence is
`DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived_of_isProper`, which
holds in every degree and needs only that `f` be quasi-compact and quasi-separated. This file is
about the finite-type conclusion.

Two things are proved. The first is the opening move of the source's proof — the question is
local on `Y`, so it suffices to bound the sections over each affine open — isolated as a
criterion for a quasi-coherent module to be of finite type. The second is the case `d = 0` of the
tag, in full and unconditionally: a proper morphism whose fibres all have dimension at most `0`
is **finite** (Zariski's main theorem), the zeroth right derived functor of the pushforward is
the pushforward, and the pushforward of a quasi-coherent module of finite type along a finite
morphism is of finite type — which is proved here, with no hypothesis on `Y` at all.

The case `d > 0` is **not** proved; see the implementation notes for what it needs.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeFiniteType.isFiniteType_of_forall_moduleFinite_sections`: a
  quasi-coherent module whose sections over every affine open form a finite module is of finite
  type. No hypothesis on the scheme.
* `AlgebraicGeometry.locallyQuasiFinite_of_forall_topologicalKrullDim_fiber_le_zero` and
  `AlgebraicGeometry.isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero`: a
  morphism locally of finite type whose fibres all have dimension at most `0` is locally
  quasi-finite, and a proper such morphism is finite.

## Implementation notes

**No `@[stacks 0EX4]` attribute is attached to anything here.** The tag asserts the finite-type
conclusion for every `d`, and what is proved is the case `d = 0` together with a reduction of the
general case. The quasi-coherence clause of the tag already carries its own `@[stacks 0EX4]` in
`library/SchemeTheory/CohomologyOfSchemes/HigherDirectImageQcqs/Qcqs.lean`.

**What the case `d > 0` needs.** The source's route is: reduce to `Y = Spec R` affine, where the
conclusion is that `H ᵈ (X, F)` is a finite `R`-module ([Stacks, Tag 01XK] identifies it with the
global sections of `R ᵈ f_* F`); write `X` as a cofiltered limit of schemes proper and of finite
presentation over `Y` ([Stacks, Tag 09ZR]) with the fibre bound preserved at some stage
([Stacks, Tag 05M5]) to reduce to `f` of finite presentation; present `F` as a quotient of a
finitely presented module ([Stacks, Tag 086M]), the surjectivity on `H ᵈ` coming from the
vanishing of `H ᵈ ⁺ ¹` of the kernel ([Stacks, Tag 0E7D]); write `Y` as a cofiltered limit of
spectra of Noetherian rings and descend the whole situation to a finite stage
([Stacks, Tags 01ZM, 081F, 01ZR]); and finally invoke top-degree base change
([Stacks, Tag 0EX3]) to write `H ᵈ (X, F) = H ᵈ (X₀, F₀) ⊗_{R₀} R`, which is finite because
`H ᵈ (X₀, F₀)` is — **the finiteness theorem for the cohomology of a proper morphism over a
Noetherian base, [Stacks, Tag 02O6]**. That last input is the hard core: it is the same core as
[Stacks, Tag 02O5], it is proved by dévissage over Chow's lemma, and that proof is
`AlgebraicGeometry.ProperCoherenceWitness.moduleFinite_cohomology`, which carries no hypothesis.
Of the other inputs, [Stacks, Tag 0E7D] and [Stacks, Tag 0EX3] have their reductions
formalized in `StacksDraft/AlgebraicGeometry/F3b/TopDegreeBaseChange/`, each with its own affine
case carried as a hypothesis, and [Stacks, Tags 09ZR, 086M, 081F] are absent.

**Why the sections criterion has no Noetherian hypothesis.** Condition (4) of
[Stacks, Tag 01XZ] implies condition (2) by
`DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_cover_isFiniteTildeOn`, which assumes
nothing about the scheme; it is only the implications *into* coherence that need local
Noetherianness, and those are in
`library/SchemeTheory/CohomologyOfSchemes/CoherenceCriteria/Basic.lean`. So the finite-type half of
[Stacks, Tag 01Y6] — the pushforward along a finite morphism — holds without any hypothesis on
the target, where the coherence half proved in
`library/SchemeTheory/CohomologyOfSchemes/FiniteDirectImageCoherent/Basic.lean` needs
`IsLocallyNoetherian`.

**`AlgebraicGeometry.isLocallyNoetherian_fiber_of_locallyOfFiniteType` is not proved here.** It
lives in `library/SchemeTheory/Varieties/Defs/Fibre.lean`, next to the instance
`AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField` that supplies its
only input, in a module whose import closure is three Mathlib files. It carries the hypothesis
in its name because the unqualified `AlgebraicGeometry.isLocallyNoetherian_fiber`
(`Morphisms/CohenMacaulay/FibreStalk.lean:313`) is a *different* statement, asking for
`IsLocallyNoetherian X` and no finiteness of `f`.

## References

* [Stacks Project, Tag 0EX4](https://stacks.math.columbia.edu/tag/0EX4)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 02OH](https://stacks.math.columbia.edu/tag/02OH)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE

universe u

namespace AlgebraicGeometry

/-! ### Fibres of dimension zero -/

/-- **A morphism locally of finite type all of whose fibres have dimension at most `0` is
locally quasi-finite.** Each fibre is locally Noetherian, hence locally Artinian by its
dimension bound, hence discrete. -/
theorem locallyQuasiFinite_of_forall_topologicalKrullDim_fiber_le_zero {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hdim : ∀ y : Y, topologicalKrullDim (f.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞)) :
    LocallyQuasiFinite f := by
  rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
  intro y
  have := isLocallyNoetherian_fiber_of_locallyOfFiniteType f y
  have : IsLocallyArtinian (f.fiber y) :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero (by simpa using hdim y)
  exact _root_.isDiscrete_iff_discreteTopology.mpr
    ((f.fiberHomeo y).discreteTopology_iff.mp inferInstance)

/-- **A proper morphism all of whose fibres have dimension at most `0` is finite.** This is
Zariski's main theorem, [Stacks, Tag 02OH], in Mathlib's form
`AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`. -/
@[ega "III 4.4.5" "special case", ega "IV 18.12.4"]
theorem isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f]
    (hdim : ∀ y : Y, topologicalKrullDim (f.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞)) :
    IsFinite f :=
  have : LocallyQuasiFinite f :=
    locallyQuasiFinite_of_forall_topologicalKrullDim_fiber_le_zero f hdim
  IsFinite.of_isProper_of_locallyQuasiFinite f

end AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.TopDegreeFiniteType

/-! ### Finite type from the sections over the affine opens -/

/-- **A quasi-coherent module whose sections over every affine open form a finite module is of
finite type.** This is (4) ⇒ (2) of [Stacks, Tag 01XZ], which needs no hypothesis on the scheme:
the affine opens cover, and over each of them the module is the sheaf associated with a finite
module. -/
theorem isFiniteType_of_forall_moduleFinite_sections {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (h : ∀ U : X.affineOpens, Module.Finite Γ(X, U.1) Γ(F, U.1)) :
    F.IsFiniteType :=
  (isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn F
    (exists_affineOpenCover_isFiniteTildeOn F fun U hU =>
      FiniteDirectImageCoherent.isFiniteTildeOn_of_moduleFinite_sections F ⟨U, hU⟩
        (h ⟨U, hU⟩))).2

end DCAG.AlgebraicGeometry.TopDegreeFiniteType

end
