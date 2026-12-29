/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjective/QuasiProjectiveOfHQuasiProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.ImmersionTwistGapUniform
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjective
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.ConstructionsOfSchemes.TwistInvertibleOverBase.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Quasi-projective and H-quasi-projective morphisms compared

An H-quasi-projective morphism `f : X ⟶ S` — one admitting a quasi-compact immersion
`i : X ⟶ ℙⁿ_S` over `S` — is quasi-projective: it is of finite type, and `i^* 𝒪(1)` is an
invertible `𝒪_X`-module ample relative to `f`. That is [Stacks, Tag 01VY], and it is the easy
half of [Stacks, Tag 01VZ], which compares the two notions *locally over the base*: `f` is
locally quasi-projective exactly when the base has an open covering over whose members `f` is
H-quasi-projective. Both halves of that equivalence are proved below, with no hypothesis.

Finite type is read off the factorisation, `i` being an immersion and `ℙⁿ_S ⟶ S` proper. The
relatively ample module is produced by [Stacks, Tag 01VN] in the form
`DCAG.RelativeVeryAmple.isRelativelyAmple_of_hasRelativeTwistImmersion`, whose input is an
immersion over the base onto a scheme carrying a module ample relative to *its* structure
morphism. The module is `𝒪(1)` on `ℙⁿ_S`, and the relative ampleness it needs is proved here for
an arbitrary base.

## Main results

* `DCAG.HProjective.isAmple_twistingSheafAtUniverse`: `𝒪(1)` is ample on the integral model
  `ℙⁿ_ℤ`.
* `DCAG.HProjective.isRelativelyAmple_projectiveSpaceTwistingSheaf`: **`𝒪(1)` is ample relative
  to `ℙⁿ_S ⟶ S`, with no hypothesis on `S`.** [Stacks, Tag 01VK] gives this over an affine base;
  the general case is proved here by base change, see below.
* `DCAG.HProjective.isQuasiProjective_of_isHQuasiProjective`: **Stacks Tag 01VY.**

## The two spellings of quasi-projectivity

The repository carries two definitions of each of the notions of [Stacks, Tag 01VW]:
`DCAG.HProjective.IsQuasiProjective`, over `DCAG.RelativeAmple.IsRelativelyAmple` and
`DCAG.Ample.IsAmple`, and `AlgebraicGeometry.IsQuasiProjective`, over
`DCAG.RelativeAmple.IsRelativelyAmple` and
`AlgebraicGeometry.Scheme.Modules.IsAmple`. The invertibility binders and the module pullbacks of
the two relative-ampleness predicates agree definitionally, and their two notions of absolute
ampleness are the same condition by `DCAG.PowerFamilyBridge.modulesIsAmple_iff_isAmple`; so
`DCAG.AmpleBridge.isRelativelyAmple_iff_isRelativelyAmple` and
`DCAG.HProjective.modulesIsQuasiProjective_iff_isQuasiProjective` identify them with no new
mathematics. Tag 01VZ is stated over the `AlgebraicGeometry` spellings, because
`AlgebraicGeometry.IsLocallyQuasiProjective` and `AlgebraicGeometry.IsHQuasiProjective` are the
declarations carrying the Tag 01VW attribute; the two spellings of H-quasi-projectivity are
already equal by `rfl`, via `DCAG.HProjective.over_projectiveSpaceOver`.

## Stacks Tag 01VZ

The implication (2) ⟹ (1) is Tag 01VY applied over each member of the covering, exactly as in the
source.

For (1) ⟹ (2) the source reduces to an affine base. Here that reduction is performed by passing
to `AlgebraicGeometry.Scheme.OpenCover.affineRefinement`: over an affine member of the base
covering, relative ampleness *is* absolute ampleness by [Stacks, Tag 01VK]
(`DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple`), which is the service the source
takes from Lemma 01VT, and then [Stacks, Tag 01VS]
(`DCAG.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple`, through
`DCAG.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine`) produces the immersion
into projective space. Quasi-compactness and local finite type descend to the restriction because
both are Zariski-local at the target.

Tag 01VK is what [Stacks, Tag 01VT] supplies over an affine base: it is the equivalence
`DCAG.AmpleRelativeFiniteType.isAmple_iff_isRelativelyAmple` read off that tag's list, and it
is used here in the primitive form.

`DCAG.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine` is stated with Tag 01VS
as a named hypothesis, `DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform`. That
hypothesis is a theorem, `DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform`, so nothing
below carries it.

## The base change over an affine open of the base

Relative ampleness, [Stacks, Tag 01VH], asks for ampleness of `𝒪(1)` restricted to `p⁻¹(V)` for
every affine open `V` of `S`, where `p : ℙⁿ_S ⟶ S`. Since `𝒪(1)` on `ℙⁿ_S` is by definition the
pullback of `𝒪(1)` on `ℙⁿ_ℤ` along `q : ℙⁿ_S ⟶ ℙⁿ_ℤ`, its restriction to `p⁻¹(V)` is the pullback
along the composite `p⁻¹(V) ⟶ ℙⁿ_S ⟶ ℙⁿ_ℤ`, and that composite is an **affine** morphism:
pasting the pullback square of `AlgebraicGeometry.morphismRestrict` onto the one defining `ℙⁿ_S`
exhibits it as the base change of `V ⟶ Spec ℤ` along `ℙⁿ_ℤ ⟶ Spec ℤ`, and `V` and the terminal
scheme are both affine. Ampleness then travels along it by [Stacks, Tag 0B3E] for an affine
morphism, which is unconditional.

## Implementation notes

**No identification of `p⁻¹(V)` with `ℙⁿ_V` is made.** The affineness of the composite to the
integral model is all the base change is used for, and it is read directly off the pasted square,
so no isomorphism of schemes and no transport of modules across one appears below.

**The two spellings of the module pullback are the same functor.** `𝒪(1)` on `ℙⁿ_S` is written
with `AlgebraicGeometry.Scheme.Modules.pullback` while relative ampleness is written with
`RingedSpaceModuleAdjunction.modulePullback`; the two agree by `rfl`, so the isomorphisms of
`library/SchemeTheory/MorphismsOfSchemes/RelativeVeryAmple/Basic.lean` apply with no bridge.

## References

* [Stacks Project, Tag 01VY](https://stacks.math.columbia.edu/tag/01VY)
* [Stacks Project, Tag 01VZ](https://stacks.math.columbia.edu/tag/01VZ)
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01VK](https://stacks.math.columbia.edu/tag/01VK)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [EGA II, Proposition 5.3.4 (i)]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.HProjective

/-! ### The hyperplane sheaf on the integral model -/

section Integral

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **`𝒪(1)` is ample on the integral model `ℙⁿ_ℤ`.** Projective space over the integers is
`Proj` of the polynomial ring in `n + 1` variables graded by total degree, and the coordinates
cover it by affine standard opens in degree one. -/
theorem isAmple_twistingSheafAtUniverse (n : ℕ) :
    IsAmple (projectiveSpaceAtUniverse.{u} n) (twistingSheafAtUniverse.{u} n) :=
  DCAG.ProjectiveSpace.isAmple_twistingSheaf_one (ULift.{u} ℤ) n

end Integral

/-! ### Relative ampleness of the hyperplane sheaf over an arbitrary base -/

/-- **The preimage of an affine open of the base maps affinely to the integral model.** The
square of `AlgebraicGeometry.morphismRestrict` over `V` pasted onto the square defining `ℙⁿ_S`
exhibits `p⁻¹(V) ⟶ ℙⁿ_ℤ` as the base change of `V ⟶ Spec ℤ` along `ℙⁿ_ℤ ⟶ Spec ℤ`, and a morphism
between affine schemes is affine. -/
theorem isAffineHom_preimage_ι_comp_toIntegralAtUniverse (n : ℕ) {S : Scheme.{u}}
    (V : S.Opens) (hV : IsAffineOpen V) :
    IsAffineHom (((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι ≫
      projectiveSpaceOver.toIntegralAtUniverse n S) := by
  have : IsAffine V.toScheme := hV
  have hbase : IsPullback (projectiveSpaceOver n S ↘ S)
      (projectiveSpaceOver.toIntegralAtUniverse n S) (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) := IsPullback.of_hasPullback _ _
  have hterm : IsAffineHom (V.ι ≫ terminal.from S) := by
    rw [show V.ι ≫ terminal.from S = terminal.from V.toScheme from terminal.hom_ext _ _]
    infer_instance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    ((isPullback_morphismRestrict (projectiveSpaceOver n S ↘ S) V).paste_vert hbase) hterm

/-- **`𝒪(1)` restricted to the preimage of an affine open of the base is ample.** It is the
pullback of `𝒪(1)` on `ℙⁿ_ℤ` along the affine morphism of
`DCAG.HProjective.isAffineHom_preimage_ι_comp_toIntegralAtUniverse`, and ampleness pulls back
along an affine morphism. -/
theorem isAmple_preimage_projectiveSpaceTwistingSheaf (n : ℕ) {S : Scheme.{u}}
    (V : S.Opens) (hV : IsAffineOpen V) :
    IsAmple ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).toScheme
      ((modulePullback ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj
        (projectiveSpaceTwistingSheaf n S)) := by
  have := isAffineHom_preimage_ι_comp_toIntegralAtUniverse n V hV
  refine (DCAG.RelativeVeryAmple.isAmple_congr _ _
    (hN := DCAG.InvertiblePullback.isInvertibleModule_pullback
      ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι (projectiveSpaceTwistingSheaf n S))
    (hN' := DCAG.InvertiblePullback.isInvertibleModule_pullback
      (((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι ≫
        projectiveSpaceOver.toIntegralAtUniverse n S) (twistingSheafAtUniverse.{u} n))
    (DCAG.RelativeVeryAmple.modulePullbackPairIso
      ((projectiveSpaceOver n S ↘ S) ⁻¹ᵁ V).ι
      (projectiveSpaceOver.toIntegralAtUniverse n S) (twistingSheafAtUniverse.{u} n))).mpr
    (DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom _ _
      (isAmple_twistingSheafAtUniverse n))

/-- **`𝒪(1)` is ample relative to the structure morphism of `ℙⁿ_S`, for every base scheme `S`.**
The structure morphism is proper, hence quasi-compact, and
`DCAG.HProjective.isAmple_preimage_projectiveSpaceTwistingSheaf` is the condition of
[Stacks, Tag 01VH] at each affine open of the base. -/
@[sga "6 VIII 3.1" "special case"]
theorem isRelativelyAmple_projectiveSpaceTwistingSheaf (n : ℕ) (S : Scheme.{u}) :
    DCAG.RelativeAmple.IsRelativelyAmple (projectiveSpaceOver n S ↘ S)
      (projectiveSpaceTwistingSheaf n S) := by
  have := isProper_projectiveSpaceOver n S
  exact ⟨inferInstance, isAmple_preimage_projectiveSpaceTwistingSheaf n⟩

/-! ### Stacks Tag 01VY -/

/-- **Stacks Tag 01VY: an H-quasi-projective morphism is quasi-projective.** Let
`i : X ⟶ ℙⁿ_S` be a quasi-compact immersion with `i ≫ (ℙⁿ_S ↘ S) = f`. Then `f` is of finite
type, because `i` is an immersion and `ℙⁿ_S ⟶ S` is proper, and `i^* 𝒪(1)` is an invertible
module ample relative to `f` by [Stacks, Tag 01VN], `𝒪(1)` being ample relative to
`ℙⁿ_S ⟶ S`. -/
@[stacks 01VY]
theorem isQuasiProjective_of_isHQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : IsHQuasiProjective f) : IsQuasiProjective f := by
  obtain ⟨n, i, hi, hqc, hif⟩ := hf
  have := isProper_projectiveSpaceOver n S
  have hft : LocallyOfFiniteType f := by rw [← hif]; infer_instance
  have hqcf : QuasiCompact f := by rw [← hif]; infer_instance
  exact ⟨⟨hft, hqcf⟩, (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n S),
    inferInstance, DCAG.RelativeVeryAmple.isRelativelyAmple_of_hasRelativeTwistImmersion
      DCAG.SectionExtension.amplePullbackGap f _ hqcf
      ⟨projectiveSpaceOver n S, projectiveSpaceOver n S ↘ S, projectiveSpaceTwistingSheaf n S,
        inferInstance, i, hi, hif, isRelativelyAmple_projectiveSpaceTwistingSheaf n S,
        ⟨Iso.refl _⟩⟩⟩

end DCAG.HProjective

end
