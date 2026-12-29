/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/VeryAmplePowersUniformDegree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample

/-!
# Stacks Tag 01VU, the implication (1) ⟹ (3): very ample powers over a finite affine cover

Stacks Tag 01VU says that for `f : X ⟶ S` of finite type with `S` quasi-compact and `L` an
invertible `𝒪_X`-module, the three conditions

1. `L` is `f`-ample,
2. `L ^⊗ d` is `f`-very ample for some `d ≥ 1`,
3. `L ^⊗ d` is `f`-very ample for every sufficiently large `d`,

are equivalent. The source proves (3) ⟹ (2) trivially, (2) ⟹ (1) by Tag 01VN, and (1) ⟹ (3) by
choosing a finite affine open covering `S = V₁ ∪ ⋯ ∪ V_m`, applying Tag 01VT to each
`f⁻¹(Vᵢ) ⟶ Vᵢ` to obtain a single `d₀` that works for all of them, and then glueing with Tag
01VR.

The two implications that end in (1) are proved in
`library/SchemeTheory/MorphismsOfSchemes/RelativeVeryAmple/Basic.lean`
(`DCAG.RelativeVeryAmple.isRelativelyAmple_of_exists_hasRelativeTwistImmersion_tensorPowModule`
and `isRelativelyAmple_of_eventually_hasRelativeTwistImmersion_tensorPowModule`), with the
projective bundle generalised away and Stacks Tag 0B3E taken as the named hypothesis
`DCAG.RelativeVeryAmple.AmplePullbackGap`. **This file does the first two steps of the source's
(1) ⟹ (3)**: the finite affine covering of the base, and the single uniform degree bound on it.

## Why the conclusion here is `ℙⁿ`, and why that is not a weakening

Relative very ampleness, Stacks Tag 01VM, quantifies over the projective bundle `𝐏(E)` of a
quasi-coherent `𝒪_S`-module. This file states its conclusion with projective space instead, and
Tag 01VU itself, with `𝐏(E)`, is proved elsewhere (see "Where Tag 01VU is"). Writing *some*
weaker surrogate would have been worthless: the natural weak one,
`DCAG.RelativeVeryAmple.HasRelativeTwistImmersion`, is satisfied by `P = X`, `M = L ^⊗ d`,
`i = 𝟙` as soon as `L ^⊗ d` is relatively ample
(`DCAG.RelativeVeryAmple.hasRelativeTwistImmersion_self`), so (1) ⟹ (3) in that surrogate is
a triviality and proves nothing.

The conclusion used here goes the other way. It is
`DCAG.AmpleProjectiveImmersion.HasImmersionTwistOver`: an immersion into *projective space*
`ℙⁿ_V` over the base, carrying `𝒪(1)` to the module. Over a base `V` this is **stronger** than
relative very ampleness over `V` — it is the case `E = 𝒪_V^{n+1}` of Tag 01VM — and it is exactly
clause (5)/(6) of Tag 01VT, which is the clause the source's proof of (1) ⟹ (3) actually produces
before quoting "projective space is a projective bundle". So the implication proved below implies
the one Tag 01VU wants, degree for degree and open for open; nothing is weakened, and the
conclusion is not satisfiable by an identity immersion.

## The one input, and that it is exactly Stacks Tag 01VS

`DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform` is
`DCAG.AmpleProjectiveImmersion.ImmersionTwistGap` — the content of Stacks Tag 01VS, the only
thing that tag still owes after
`library/SchemeTheory/MorphismsOfSchemes/AmpleProjectiveImmersion/Basic.lean` discharges everything
formal
in it — taken at every scheme, every morphism and every invertible module rather than at one.
`DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform_iff` proves, by elaboration rather
than by prose, that it is Tag 01VS verbatim at every situation and nothing more. It is stated as a
hypothesis here, and it is discharged with no hypothesis by
`DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform`
(`library/SchemeTheory/MorphismsOfSchemes/ImmersionTwistGapUniform.lean`).

## Main definitions

* `DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform`: **Stacks Tag 01VS at every
  situation**, the single input of this file.

## The route, and what each step costs

Fix an affine open `V ⊆ S` and write `U = f⁻¹(V)`.

* Relative ampleness is *defined* in this repository by ampleness of `U.ι^* L` on `U` for every
  affine open `V` of `S` (`DCAG.RelativeAmple.IsRelativelyAmple`), so the ampleness hypothesis of
  Tag 01VS is available at `V` with no work: it is `hL.2 V hV` on the nose.
* `LocallyOfFiniteType (f ∣_ V)` is Mathlib's instance on `AlgebraicGeometry.morphismRestrict`, so
  the finite-type hypothesis of Tag 01VS costs nothing either. Note that `f ∣_ V : U ⟶ V` has
  `U = f ⁻¹ᵁ V` as its source *on the nose*, which is why no transport across an equality of open
  subschemes appears anywhere below.
* Tag 01VS then produces a bound for the powers of `U.ι^* L`, whereas Tag 01VR's hypothesis is
  about the restriction of the powers of `L`. The two are identified by
  `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso`, `U.ι^* (L ^⊗ d) ≅ (U.ι^* L) ^⊗ d`, and
  `DCAG.VeryAmplePowersUniformDegree.hasImmersionTwistOver_congr` moves the conclusion across it.
* Quasi-compactness of `S` gives a *finite* affine covering, `S.affineCover.finiteSubcover`, whose
  members are affine opens by `AlgebraicGeometry.isAffineOpen_opensRange` and cover `S` by
  `AlgebraicGeometry.Scheme.OpenCover.iSup_opensRange`. The uniform bound is
  `max 1 (Finset.univ.sup d₀)` over that finite index type; the `max 1` is what makes the bound
  positive when the base is empty, where the supremum is `0`.

## Implementation notes

**The index type of the covering is existentially quantified, not a `Finset` of opens.** It is
`(S.affineCover.finiteSubcover).I₀`, which lands in `Type u` because `S.affineCover.I₀` is the
carrier of `S`; a `Finset S.Opens` would need a `DecidableEq` on `S.Opens` and buys nothing, since
every consumer of Tag 01VR's hypothesis (2) quantifies over the members one at a time.

**No invertibility instance has to be named.** The nested instance failure recorded in
`library/SchemeTheory/MorphismsOfSchemes/RelativeVeryAmple/Basic.lean` — `IsInvertibleModule` not
being
synthesized for a tensor power of a pullback — does not arise here: the only module whose
invertibility is needed is `U.ι^* L`, which is
`DCAG.InvertiblePullback.isInvertibleModule_restrict`, an instance, and
`DCAG.VeryAmplePowersUniformDegree.hasImmersionTwistOver_congr` is stated with no invertibility
hypothesis at all so that moving across `pullbackTensorPowModuleIso` needs none.

**`DCAG.Ample.tensorPowModule` is the family the proofs run over**, not Tag 01CU's
`DCAG.SheafOfModules.TensorPower.tensorPower`. That is forced: the ampleness theory, relative
ampleness and `pullbackTensorPowModuleIso` are all written over it. Nothing is lost — the two
families are isomorphic in every integer degree by
`DCAG.PowerFamilyBridge.tensorPowerIsoTensorPow`, and
`exists_finite_affine_cover_eventually_hasImmersionTwistOver_tensorPowerModule`
restates the main theorem over Tag 01CU's family, which is the one Tag 01VU is written
with. The matching transfer of the *input* is
`DCAG.PowerFamilyBridge.immersionTwistGap_iff`, so the hypothesis is one condition and not two.

**Ampleness is taken against `DCAG.Ample.IsAmple`** of
`library/SchemeTheory/PropertiesOfSchemes/Ample/Defs.lean`, which is the one of the two
declarations labelled with Stacks Tag 01PS that `DCAG.RelativeAmple.IsRelativelyAmple` and
`DCAG.AmpleProjectiveImmersion.ImmersionTwistGap` are both written over. The other,
`library/SchemeTheory/PropertiesOfSchemes/AmpleWire/Basic.lean`, is not compared with it anywhere,
so
nothing below is reachable from work stated against that one.

## Where Tag 01VU is

**Stacks Tag 01VU is proved, and nothing in this file carries its label.** The tag is
`DCAG.VeryAmplePowersQuasiCompactBase.tfae`, with (1) ⟹ (3) as
`DCAG.VeryAmplePowersQuasiCompactBase.eventuallyVeryAmplePower_of_isRelativelyAmple`, in
`StacksFrontier/AlgebraicGeometry/VeryAmplePowersQuasiCompactBase/Basic.lean`. It is stated with
Tag 01VM's `DCAG.VeryAmpleTwist.IsRelativelyVeryAmple`, an immersion over `S` into the
relative `Proj` of the symmetric algebra of a quasi-coherent module. Its glueing step, Tag 01VR's
(2) ⟹ (1), is `DCAG.VeryAmpleGlue.isRelativelyVeryAmple_of_cover`, and its local step keeps
the generating families of sections
(`DCAG.QuasiProjectiveCompactification.eventually_familyImmersionTwist`) rather than going
through the immersion-only conclusion of this file. The input
`DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform` is itself a theorem,
`DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform`.

**The finite-type hypothesis is used only through `LocallyOfFiniteType`.** Tag 01VU states
its conditions under `CompactSpace S`, `LocallyOfFiniteType f` and `QuasiCompact f`. The results
below use `CompactSpace S` and `LocallyOfFiniteType f`; quasi-compactness of `f` enters only as the
first component of relative ampleness, so it is never assumed separately.

## References

* [Stacks Project, Tag 01VU](https://stacks.math.columbia.edu/tag/01VU)
* [Stacks Project, Tag 01VT](https://stacks.math.columbia.edu/tag/01VT)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01VR](https://stacks.math.columbia.edu/tag/01VR)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample
open DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.VeryAmplePowersUniformDegree

/-! ### Stacks Tag 01VS as a named hypothesis -/

/-- **Stacks Tag 01VS at every situation**, the single input of this file:
`DCAG.AmpleProjectiveImmersion.ImmersionTwistGap` — all sufficiently high tensor powers of an
ample invertible module on a scheme locally of finite type over a base are `𝒪(1)` pulled back
along an immersion into projective space over that base — taken for every scheme, every morphism
and every invertible module.

It is quantified over the situation because Tag 01VU's proof applies Tag 01VT to the restriction
`f⁻¹(V) ⟶ V` of `f` over each member of an affine covering of the base, which is a different
situation for each member. `DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform_iff` shows
this is Tag 01VS verbatim and nothing more. -/
def ImmersionTwistGapUniform : Prop :=
  ∀ (A B : Scheme.{u}) (g : A ⟶ B) (N : A.Modules) [IsInvertibleModule A N],
    ImmersionTwistGap g N (tensorPowModule A N)

end DCAG.VeryAmplePowersUniformDegree

end
