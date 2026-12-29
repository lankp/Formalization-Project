/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleAffineBaseTFAE/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.MorphismsOfSchemes.VeryAmplePowersUniformDegree.Basic

/-!
# Stacks Tag 01VT: ampleness over an affine base, from named hypotheses

Stacks Tag 01VT says that for `f : X ⟶ S` of finite type with `S` **affine** and `L` an
invertible `𝒪_X`-module, six conditions are equivalent:

1. `L` is ample on `X`;
2. `L` is `f`-ample;
3. `L ^⊗ d` is `f`-very ample for some `d ≥ 1`;
4. `L ^⊗ d` is `f`-very ample for every `d ≫ 1`;
5. for some `d ≥ 1` there are `n ≥ 1` and an immersion `i : X ⟶ ℙⁿ_S` over `S` with
   `L ^⊗ d ≅ i^* 𝒪(1)`;
6. the same, for every `d ≫ 1`.

This file proves the equivalence of (1), (2), (5) and (6) from three named hypotheses. All six
conditions are proved with no named input as `DCAG.AmpleRelativeFiniteType.tfae_six`, which
carries the Stacks Tag 01VT attribute; none is attached here.

## The named hypotheses

* `DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform` is **Stacks Tag 01VS**: all
  sufficiently high tensor powers of an ample invertible module on a scheme locally of finite
  type over `S` are `𝒪(1)` pulled back along an immersion into `ℙⁿ_S`
  (`DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform_iff`). It drives (1) ⟹ (6).
* `DCAG.TwistAmpleOverAffine.TwistAmpleOverAffine` is the statement that, over an affine base,
  `𝒪(1)` is an
  invertible ample module on `ℙⁿ_S`. It drives (5) ⟹ (2). It is proved as
  `DCAG.ProjectiveSpace.twistAmpleOverAffine`.
* `DCAG.RelativeVeryAmple.AmplePullbackGap` is the Tag 0B3E premise on which
  `DCAG.RelativeVeryAmple.isRelativelyAmple_of_hasRelativeTwistImmersion` proves Stacks
  Tag 01VN, that relative ampleness is inherited along an immersion over the base.

## The route

The cycle is (1) ⟹ (6) ⟹ (5) ⟹ (2) ⟹ (1).

* **(1) ⟹ (6)** is Tag 01VS at the single situation `(X, S, f, L)`. Over an affine base no
  covering of `S` and no glueing (Stacks Tag 01VR, as in Tag 01VU) is needed.
* **(6) ⟹ (5)** is `DCAG.RelativeVeryAmple.exists_one_le_and_of_eventually`.
* **(5) ⟹ (2)** builds `DCAG.RelativeVeryAmple.HasRelativeTwistImmersion` at `P = ℙⁿ_S`,
  `M = 𝒪(1)` from the immersion of (5) and the relative ampleness of `𝒪(1)` given by
  `DCAG.TwistAmpleOverAffine.isRelativelyAmple_projectiveSpaceTwistingSheaf`, and then applies Tag
  01VN in
  the form
  `DCAG.RelativeVeryAmple.isRelativelyAmple_of_exists_hasRelativeTwistImmersion_tensorPowModule`.
* **(2) ⟹ (1)** and **(1) ⟹ (2)** are the two halves of
  `DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple`, **Stacks Tag 01VK, which is
  unconditional**.

## Main definitions

* `DCAG.TwistAmpleOverAffine.projectiveSpaceHom`: the structure morphism `ℙⁿ_S ⟶ S`, which is the
  morphism
  the clause "over `S`" of conditions (5) and (6) is written against.
* `DCAG.TwistAmpleOverAffine.TwistAmpleOverAffine`: `𝒪(1)` is invertible and ample on `ℙⁿ_S` for `S`
  affine.

## Main results

* `DCAG.TwistAmpleOverAffine.isRelativelyAmple_projectiveSpaceTwistingSheaf`: `𝒪(1)` is ample
  relative to
  `ℙⁿ_S ⟶ S`, from `DCAG.TwistAmpleOverAffine.TwistAmpleOverAffine` by Tag 01VK.
* `DCAG.TwistAmpleOverAffine.hasRelativeTwistImmersion_of_hasImmersionTwistOver`: an immersion into
  `ℙⁿ_S`
  over `S` is a `HasRelativeTwistImmersion` witness.
* `DCAG.TwistAmpleOverAffine.isRelativelyAmple_of_exists_hasImmersionTwistOver`: **(5) ⟹ (2)**.

## Implementation notes

**The two spellings of the module pullback.** Conditions (5) and (6) are stated with
`AlgebraicGeometry.Scheme.Modules.pullback`, as `DCAG.AmpleProjectiveImmersion` writes them,
while `DCAG.RelativeVeryAmple.HasRelativeTwistImmersion` uses
`RingedSpaceModuleAdjunction.modulePullback _.toLRSHom.toShHom`. The two are the same functor by
`rfl`, so `DCAG.TwistAmpleOverAffine.hasRelativeTwistImmersion_of_hasImmersionTwistOver` passes the
isomorphism of (5) straight through.

**No lower bound on `n`.** `DCAG.AmpleProjectiveImmersion.HasImmersionTwistOver` writes
`∃ n : ℕ, ∃ i : X ⟶ ℙⁿ_S, …` with no `1 ≤ n`, so conditions 3 and 4 of
`DCAG.TwistAmpleOverAffine.tfae`
admit `n = 0`, where `ℙ⁰_S ≅ S`. `DCAG.AmpleProjectiveImmersion.hasImmersionTwistOverPos_iff`
proves the two spellings of the clause equivalent, and
`DCAG.AmpleRelativeFiniteType.tfae_six_pos` states Tag 01VT with the source's `1 ≤ n`.

**The invertibility of `𝒪(1)` is part of the hypothesis, not an instance.**
`HasRelativeTwistImmersion` takes the invertibility of its module as an existentially bound datum,
so `DCAG.TwistAmpleOverAffine.TwistAmpleOverAffine` supplies it the same way; ampleness cannot be
stated
without it.

**`tensorPowModule` is the primary family.** `DCAG.Ample.tensorPowModule` is the family
relative ampleness, Tag 01VS and Tag 01VN are all written over; Tag 01CU's family is
`DCAG.AmpleProjectiveImmersion.tensorPowerModule`. The two are isomorphic in every integer
degree by `DCAG.PowerFamilyBridge.tensorPowerModuleIso`, and
`DCAG.TwistAmpleOverAffine.tfae_tensorPowerModule` is the same theorem over the second family.

## References

* [EGA II, Theorem 4.6.3]
* [Stacks Project, Tag 01VT](https://stacks.math.columbia.edu/tag/01VT)
* [Stacks Project, Tag 01VK](https://stacks.math.columbia.edu/tag/01VK)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
* [Stacks Project, Tag 02NN](https://stacks.math.columbia.edu/tag/02NN)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Ample
open DCAG.AmpleProjectiveImmersion
open DCAG.RelativeVeryAmple

universe u

namespace DCAG.TwistAmpleOverAffine

/-! ### The structure morphism of projective space over a base -/

/-- **The structure morphism `ℙⁿ_S ⟶ S`.** `AlgebraicGeometry.projectiveSpaceOver n S` is the
fibre product `S ×_{Spec ℤ} ℙⁿ_ℤ`, and its `CanonicallyOver` instance is the first projection;
this is the spelling the clause "over `S`" of
`DCAG.AmpleProjectiveImmersion.HasImmersionTwistOver` is written against. -/
abbrev projectiveSpaceHom (n : ℕ) (S : Scheme.{u}) : projectiveSpaceOver n S ⟶ S :=
  pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n))

/-! ### Ampleness of `𝒪(1)` over an affine base as a named hypothesis -/

/-- **Ampleness of `𝒪(1)` over an affine base, as a named hypothesis**: on projective `n`-space
over an affine scheme, the hyperplane sheaf `𝒪(1)` is an invertible module and it is ample. It is
proved as `DCAG.ProjectiveSpace.twistAmpleOverAffine`. -/
def TwistAmpleOverAffine : Prop :=
  ∀ (n : ℕ) (S : Scheme.{u}) [IsAffine S],
    ∃ hM : IsInvertibleModule (projectiveSpaceOver n S) (projectiveSpaceTwistingSheaf n S),
      letI : IsInvertibleModule (projectiveSpaceOver n S) (projectiveSpaceTwistingSheaf n S) := hM
      IsAmple (projectiveSpaceOver n S) (projectiveSpaceTwistingSheaf n S)

/-- **`𝒪(1)` is ample relative to `ℙⁿ_S ⟶ S` over an affine base**, given
`DCAG.TwistAmpleOverAffine.TwistAmpleOverAffine`. -/
theorem isRelativelyAmple_projectiveSpaceTwistingSheaf (h02NN : TwistAmpleOverAffine.{u})
    (n : ℕ) (S : Scheme.{u}) [IsAffine S] :
    ∃ hM : IsInvertibleModule (projectiveSpaceOver n S) (projectiveSpaceTwistingSheaf n S),
      letI : IsInvertibleModule (projectiveSpaceOver n S) (projectiveSpaceTwistingSheaf n S) := hM
      DCAG.RelativeAmple.IsRelativelyAmple (projectiveSpaceHom n S)
        (projectiveSpaceTwistingSheaf n S) := by
  obtain ⟨hM, hample⟩ := h02NN n S
  exact ⟨hM, (DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple
    (projectiveSpaceHom n S) _).mpr hample⟩

/-! ### From an immersion into `ℙⁿ_S` to the hypothesis of Stacks Tag 01VN -/

/-- **An immersion into `ℙⁿ_S` over `S` carrying `𝒪(1)` to `M` witnesses
`DCAG.RelativeVeryAmple.HasRelativeTwistImmersion` at `M`**, given
`DCAG.TwistAmpleOverAffine.TwistAmpleOverAffine`. -/
theorem hasRelativeTwistImmersion_of_hasImmersionTwistOver (h02NN : TwistAmpleOverAffine.{u})
    {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) (M : X.Modules) [IsInvertibleModule X M]
    (h : HasImmersionTwistOver f M) :
    DCAG.RelativeVeryAmple.HasRelativeTwistImmersion f M := by
  obtain ⟨n, i, hi, hover, ⟨e⟩⟩ := h
  obtain ⟨hM, hMample⟩ := isRelativelyAmple_projectiveSpaceTwistingSheaf h02NN n S
  exact ⟨projectiveSpaceOver n S, projectiveSpaceHom n S, projectiveSpaceTwistingSheaf n S, hM,
    i, hi, hover, hMample, ⟨e⟩⟩

/-! ### (5) ⟹ (2) -/

/-- **The implication (5) ⟹ (2) of Stacks Tag 01VT.** If some positive tensor power of `L` is
`𝒪(1)` pulled back along an immersion `X ⟶ ℙⁿ_S` over `S`, then `L` is ample relative to `f`. -/
theorem isRelativelyAmple_of_exists_hasImmersionTwistOver
    (hgap : DCAG.RelativeVeryAmple.AmplePullbackGap.{u}) (h02NN : TwistAmpleOverAffine.{u})
    {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) (L : X.Modules) [IsInvertibleModule X L]
    (hf : QuasiCompact f)
    (h : ∃ d : ℕ, 1 ≤ d ∧ HasImmersionTwistOver f (tensorPowModule X L (d : ℤ))) :
    DCAG.RelativeAmple.IsRelativelyAmple f L := by
  obtain ⟨d, hd, hwit⟩ := h
  exact isRelativelyAmple_of_exists_hasRelativeTwistImmersion_tensorPowModule hgap f L hf
    ⟨d, hd, hasRelativeTwistImmersion_of_hasImmersionTwistOver h02NN f _ hwit⟩

end DCAG.TwistAmpleOverAffine

end
