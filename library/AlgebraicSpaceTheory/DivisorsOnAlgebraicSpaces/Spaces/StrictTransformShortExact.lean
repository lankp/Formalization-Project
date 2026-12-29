/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedGlobalSections
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent

/-!
# Short exactness of strict transforms on an algebraic space

In the situation of Stacks 0862 — a morphism `b : A' ⟶ A` of algebraic spaces over `S` together
with a subspace `E ⊆ A'`, and an algebraic space `f : X ⟶ A` over `A` — let
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be a sequence of `𝒪_X`-modules which stays short exact after every base
change `Y ⟶ A`.  Stacks 0869 asserts that the strict transforms `Fᵢ'` of the `Fᵢ` then form a
short exact sequence `0 ⟶ F₁' ⟶ F₂' ⟶ F₃' ⟶ 0`.

The strict transform of a module is the quotient of its pullback to `X ×_A A'` by the subsheaf of
sections supported on the exceptional preimage `|pr_{A'}^{-1}E|`, so the two maps of the
candidate sequence come from functoriality of the cokernel, and the three assertions
`Mono`, `Exact`, `Epi` are three separate questions about that quotient.  Two of them are
settled here unconditionally.  The third is not, and is reduced to a single named statement.

## Main results

* `AlgebraicGeometry.Space.sectionSupportedIn_map` and
  `AlgebraicGeometry.Space.sectionSupportedIn_of_map` are the two halves of the behaviour of the
  support condition of Stacks 0859 under a morphism: a morphism never enlarges the support of a
  section, and a morphism injective on sections over every chart never shrinks it either.

## Implementation notes

Nothing here is specific to a blowup, or even to the exceptional preimage: the whole argument is
about the quotient of a module by its subsheaf of sections supported on a fixed subset `T` of the
points, so it is carried out at that generality and specialized at the end, exactly as
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/StrictTransform.lean` carries out
Stacks 0862 for an
arbitrary pair `(b, E)`.

Monomorphy of the left-hand map is the only one of the three assertions that needs anything about
sections.  It is the statement that a section of `pr_X^*F₁` whose image in `pr_X^*F₂` is supported
on `T` is itself supported on `T`, which is `sectionSupportedIn_of_map` applied to the injectivity
of `pr_X^*F₁ ⟶ pr_X^*F₂` on sections over every chart,
`SheafOfModules.injective_f_val_app_of_shortExact`.  Epimorphy of the right-hand map is formal.

The two diagram chases are done in an arbitrary abelian category, with every object and morphism
an opaque local hypothesis, and only then applied to `AlgebraicGeometry.Space.Modules`; carried
out directly on the sheaves they exceed the heartbeat ceiling at `whnf`, the cokernels of the
small étale site not being cheap to unfold.  The direction from epimorphy of the induced map on
supported sections to exactness is the argument of the scheme-level Stacks 080W,
`AlgebraicGeometry.strictTransformSheaf_shortExact`.  The converse is the chase that the nine
lemma packages, carried out with pullbacks rather than pseudo-elements: see the docstring of
`AlgebraicGeometry.Space.epi_of_exact_mk`.

The universal short exactness is carried as the source carries it, as a hypothesis quantified
over all cartesian squares over `A`; only its instance at `b` itself is used, so the lemmas it is
reduced to are stated with the short exactness of the single pullback `pr_X^*` instead.

## What is not done here

**Exactness in the middle is not proved, and it is the heart of Stacks 0869.**  What is proved
instead is that it is *equivalent* to epimorphy of the morphism
`AlgebraicGeometry.Space.supportedSectionsMap` induced on the subsheaves of sections supported on
the exceptional preimage.  Because that is an equivalence, granting it as a hypothesis would be
granting the conclusion, which is why no such hypothesis appears below and why the tag string
says `partial`.

The input that would discharge it is the one Stacks 0863 parts (2) and (3) supply: the
compatibility of the strict transform of a module with restriction to an étale chart, which
carries the scheme-level Stacks 080W across to algebraic spaces.  Part (1) of Stacks 0863 is
available, `AlgebraicGeometry.Space.isEtale_baseChange_blowup_of_isEtale`; parts (2) and (3) are
not, and
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/BlowupEtaleLocalization.lean` records
that in its
own "What is not proved".  The three proved lemmas of the same section of the source — Stacks
0865, 0866 and 0868, in
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/StrictTransformProperties.lean` — are
conditional on
hypotheses named `hloc` for precisely that reason.

Attacking the reduced statement directly, rather than transporting Stacks 080W, is no longer
blocked by Stacks 0859: parts (2) and (3) of that tag, which earlier records of this development
list as missing, *are* now available in
`library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/Spaces/ChartBasicOpenLocalization.lean`
(`AlgebraicGeometry.Space.sectionSupportedIn_iff_exists_pow_le_annihilator` and
`AlgebraicGeometry.Space.isQuasicoherentOnSite_supportedSectionsSubmodule`).  Three further
inputs are still wanting, and none of them is a statement about the sequence, so each would be a
legitimately weaker hypothesis than the conclusion: that the sections of a short exact sequence of
quasi-coherent modules are right exact over an affine étale chart, which this library carries as a
hypothesis wherever it is needed (see
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ShortExactQuasicoherent.lean`);
that the exceptional
preimage is cut out on an affine étale chart by a *single* function, which is the effective
Cartier divisor structure of the exceptional divisor and is unavailable because Stacks 085Q
constructs no blowup of an algebraic space; and the divisibility step of the source's argument,
which reads the universal short exactness on the closed subspace cut out by a power of that
function and needs a comparison of the sections of a pullback module with an extension of scalars
that the chart machinery of this library does not yet provide.

No quasi-coherence hypothesis is carried on the modules: nothing proved here uses it.  Stacks 0869
states its sequence for quasi-coherent modules, and quasi-coherence is one of the inputs the
missing middle-exactness argument would consume.

## References

* [Stacks Project, Tag 0869](https://stacks.math.columbia.edu/tag/0869)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 080W](https://stacks.math.columbia.edu/tag/080W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v w u

namespace AlgebraicGeometry.Space

/-! ### Supports and morphisms -/

section Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    (T : Set (points B S hS F))

/-- A morphism does not enlarge the support of a section, so it carries sections supported on
`T` to sections supported on `T`. -/
theorem sectionSupportedIn_map {G H : Modules.{u, u} B S hS F hF} (φ : G ⟶ H)
    (W : SmallEtale B S hS F) (s : G.val.obj (op W))
    (hs : SectionSupportedIn B S hS F hF T G W s) :
    SectionSupportedIn B S hS F hF T H W (φ.val.app (op W) s) :=
  fun _ hx => hs (supportOfSection_map_subset B S hS F
    ((SheafOfModules.toSheaf _).map φ) W s hx)

/-- A morphism that is injective on sections over every chart does not shrink the support of a
section either, so being supported on `T` is reflected by it. -/
theorem sectionSupportedIn_of_map {G H : Modules.{u, u} B S hS F hF} (φ : G ⟶ H)
    (hinj : ∀ V : SmallEtale B S hS F, Function.Injective (φ.val.app (op V)))
    (W : SmallEtale B S hS F) (s : G.val.obj (op W))
    (h : SectionSupportedIn B S hS F hF T H W (φ.val.app (op W) s)) :
    SectionSupportedIn B S hS F hF T G W s := by
  refine fun x hx => h ?_
  refine Set.compl_subset_compl.mpr ?_ hx
  rintro y ⟨V, g, hzero, z, hz⟩
  refine ⟨V, g, ?_, z, hz⟩
  exact hinj V ((PresheafOfModules.naturality_apply φ.val g.op s).trans
    (hzero.trans (map_zero _).symm))

end Supported

/-! ### The quotient of a module by its sections supported on a subset -/

section Quotient

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : AlgebraicSpaces B S hS} (T : Set (points B S hS X.1))

/-- The left-hand map of the short exact sequence of a submodule and its quotient is the
inclusion of the submodule, hence a monomorphism; instance search does not see through the
projection, so this is recorded for use as a local instance. -/
theorem mono_submoduleQuotientShortComplex_f (G : Modules.{u, u} B S hS X.1 X.2)
    (N : G.Submodule) : Mono (submoduleQuotientShortComplex B S hS X G N).f :=
  inferInstanceAs (Mono N.ι)

attribute [local instance] mono_submoduleQuotientShortComplex_f

/-- A section dies in the quotient by a submodule exactly when it lies in the submodule. -/
theorem cokernelπ_val_app_eq_zero_iff_mem (G : Modules.{u, u} B S hS X.1 X.2)
    (N : G.Submodule) (W : (SmallEtale B S hS X.1)ᵒᵖ) (x : G.val.obj W) :
    (cokernel.π N.ι).val.app W x = 0 ↔ x ∈ N.toSubmodule.obj W := by
  refine (SheafOfModules.exact_val_app_of_shortExact
    (shortExact_submoduleQuotientShortComplex B S hS X G N) W x).trans
    ⟨?_, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact y.property

end Quotient

end AlgebraicGeometry.Space

end
