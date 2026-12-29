/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SeparatedQuasiFiniteEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EffectiveEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingCover
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.ProperFpqcLocalAtTarget
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# Effective descent for separated locally quasi-finite morphisms along an étale chart

Stacks 02W8 says that a descent datum for an fppf covering whose members are separated and
locally quasi-finite is effective. In the shape in which this library consumes effective
descent — `AlgebraicGeometry.Space.IsEffectiveDescentAlongSurjectiveEtale` — that is the
assertion
```
AlgebraicGeometry.Space.IsEffectiveDescentAlongSurjectiveEtale B S hS
  (@AlgebraicGeometry.IsSeparated ⊓ @AlgebraicGeometry.LocallyQuasiFinite)
```
and it is the one geometric input left in Stacks 0265, by
`AlgebraicGeometry.Space.presheaf_surjective_and_etale_of_surjectiveEtaleChart`.

This file does four things towards it. It supplies the *fppf descent* of the property of
Stacks 02W8, which is what lets `AlgebraicGeometry.Space` transport effective descent between
properties at all. It assembles the middle two steps of the proof of Stacks 02W8 — that a
separated quasi-finite morphism is quasi-affine (Stacks 02LR) and that quasi-affine morphisms
descend effectively (Stacks 0247) — into effective descent for separated *quasi-finite*
morphisms, with those two steps as named hypotheses. It proves that effective descent may be
verified after refining the covering, which is the role of Descent, Lemma 35.36.2 in the
source. And it proves the glueing step, Descent, Lemma 35.35.13: effective descent follows
from a Zariski covering of the descended sheaf by representable open subfunctors, with no
further hypothesis.

## Main results

* `AlgebraicGeometry.descendsAlong_fppf_of_descendsAlong_fpqc` is Mathlib's upgrade of fpqc
  descent to fppf descent, as a named theorem: the instance does not fire on a concrete
  property.
* `AlgebraicGeometry.isSeparated_inf_locallyQuasiFinite_descendsAlong_fppf` and
  `AlgebraicGeometry.isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_descendsAlong_fppf`
  state that separatedness together with local quasi-finiteness, and together with local
  quasi-finiteness and being locally of finite type, satisfy fppf descent.
* `AlgebraicGeometry.Space.presheaf_surjective_and_etale_of_locallyOfFiniteType_chart`
  is the atlas clause of Stacks 0265 obtained from effective descent at the property of Stacks
  02W8 proper, namely separated, locally quasi-finite *and locally of finite type* morphisms.

## Implementation notes

**The property of the target statement is larger than the property of Stacks 02W8.** Mathlib's
`AlgebraicGeometry.LocallyQuasiFinite` is `AlgebraicGeometry.HasRingHomProperty` for
`RingHom.QuasiFinite`, and `Algebra.QuasiFinite` deliberately omits the finite-type condition
which Stacks 00PL imposes: it asks only that every fibre `κ(p) ⊗_R S` be a finite-dimensional
`κ(p)`-vector space. So `@AlgebraicGeometry.IsSeparated ⊓ @AlgebraicGeometry.LocallyQuasiFinite`
is a strictly larger class of morphisms than the separated locally quasi-finite morphisms of
Stacks 02W8, which are
`@AlgebraicGeometry.IsSeparated ⊓ @AlgebraicGeometry.LocallyQuasiFinite ⊓
@AlgebraicGeometry.LocallyOfFiniteType`, and effective descent at the larger class does **not**
follow from Stacks 02W8. The proof of Stacks 02W8 passes through Stacks 02LR, that a
quasi-compact separated locally quasi-finite morphism is quasi-affine, which is a form of
Zariski's main theorem and is false without the finite-type hypothesis. The inclusion is strict
already for affine morphisms: `Spec ℚ ⟶ Spec ℤ` is a monomorphism, hence separated, and it is
locally quasi-finite in Mathlib's sense, since `ℚ ⊗[ℤ] ℚ = ℚ` and `ℤ/p ⊗[ℤ] ℚ = 0`, while `ℚ` is
not a finitely generated `ℤ`-algebra. Everything here is therefore stated at the smaller,
correct property, and
`AlgebraicGeometry.Space.presheaf_surjective_and_etale_of_locallyOfFiniteType_chart`
shows that the smaller property still supplies the atlas clause which Stacks 0265 needs: the
relation of an étale equivalence relation is étale, hence locally of finite type.

**What is still missing.** The source proves Stacks 02W8 in five steps: reduce to a single
faithfully flat covering of affines (Descent, Lemma 35.36.2); enlarge an affine open of the
source to a quasi-compact open stable under the descent datum, using universal openness of flat
morphisms of finite presentation (Stacks 01UA); observe that such an open is quasi-affine over
the base (Stacks 02LR); descend it (Stacks 0247); and glue the descended pieces (Descent, Lemma
35.35.13). The third and fourth steps are exactly the two hypotheses of
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isSeparated_inf_quasiFinite`,
so that theorem is the quasi-compact case of Stacks 02W8. The fifth step is
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_zariskiCover`. The first
step is half-done: its refinement half is
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_refinement`, while its
reduction to an affine *base* needs the Zariski glueing `AlgebraicGeometry.HasZariskiGluing`
— which is no longer an obstacle, since that is proved outright as
`AlgebraicGeometry.hasZariskiGluing` in
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingCover`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ZariskiGluingCover.lean:437`).

What is left is therefore the **second** step, and it is the only one left: produce, for each
quasi-compact open of the chart which is stable under the descent datum, an open subfunctor of
`X ×[Y] yoneda.obj a` cutting it out, and check that those subfunctors cover. The tool for the
first half is `AlgebraicGeometry.Space.openSubspaceOfPoints` together with
`AlgebraicGeometry.Space.presheaf_isOpenImmersion_ι_openSubspaceOfPoints`, which asks only that
the set of points be open and in particular does **not** require the ambient presheaf to be an
algebraic space — so it applies to `X ×[Y] yoneda.obj a` before anything is known about it. The
openness of the set of points is where the universal openness of Stacks 01UA enters, and the
quasi-compactness of the enlarged open is where the reduction to an affine covering of an
affine base is needed.

`AlgebraicGeometry.descendsAlong_fppf_of_descendsAlong_fpqc` duplicates the private
`descendsAlong_fppf` of `AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EffectiveEtaleDescent`; on a
dedup pass the two should become one public theorem in this file.

The refinement theorem carries no hypothesis on `P` at all: a morphism satisfying
`CategoryTheory.MorphismProperty.relative` is stable under base change for free, by
`CategoryTheory.MorphismProperty.relative_isStableUnderBaseChange`, so the datum over the
refinement is obtained from the datum over the original covering with no stability assumption.
The refining morphism `p` itself is not required to be surjective or étale — only the composite
`p ≫ q` is, since that is the covering the hypothesis is applied to.

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 02LR](https://stacks.math.columbia.edu/tag/02LR)
* [Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247)
* [Stacks Project, Tag 01UA](https://stacks.math.columbia.edu/tag/01UA)
* [Stacks Project, Tag 0265](https://stacks.math.columbia.edu/tag/0265)
* [Stacks Project, Tag 00PL](https://stacks.math.columbia.edu/tag/00PL)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### fppf descent of the property of Stacks 02W8 -/

/-- Mathlib's upgrade of fpqc descent to fppf descent, as a named theorem: a property of
morphisms of schemes which is Zariski local on the target and descends along the surjective flat
quasi-compact morphisms descends along the surjective flat morphisms of finite presentation.

The corresponding instance does not fire by synthesis when the property is concrete, so every
use has to go through a statement whose property is a variable. -/
theorem descendsAlong_fppf_of_descendsAlong_fpqc (P : MorphismProperty Scheme.{u})
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] [IsZariskiLocalAtTarget P] :
    P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  inferInstance

/-- Separatedness together with local quasi-finiteness is Zariski local on the target. -/
theorem isSeparated_inf_locallyQuasiFinite_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u}) :=
  have : IsZariskiLocalAtTarget (@LocallyQuasiFinite : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.QuasiFinite)
  MorphismProperty.IsLocalAtTarget.inf _ _

/-- Separatedness together with local quasi-finiteness is stable under base change. -/
theorem isSeparated_inf_locallyQuasiFinite_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u}) :=
  .inf

/-- The property of Stacks 02W8 is stable under base change. -/
theorem isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u}) :=
  have := isSeparated_inf_locallyQuasiFinite_isStableUnderBaseChange.{u}
  .inf

/-- Separated locally quasi-finite morphisms satisfy fppf descent: if the base change of `g`
along a surjective flat morphism of finite presentation is separated and locally quasi-finite,
then so is `g`.

This is the conjunction of the separated case of Stacks 02KU and the locally quasi-finite case
of Stacks 02VI, both of which this library proves for the fpqc coverings, upgraded to the fppf
coverings. -/
theorem isSeparated_inf_locallyQuasiFinite_descendsAlong_fppf :
    MorphismProperty.DescendsAlong
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have := isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have := isSeparated_inf_locallyQuasiFinite_isZariskiLocalAtTarget.{u}
  have : MorphismProperty.DescendsAlong
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := MorphismProperty.DescendsAlong.inf
  descendsAlong_fppf_of_descendsAlong_fpqc _

/-- The property of Stacks 02W8 — separated, locally quasi-finite and locally of finite type —
satisfies fppf descent. -/
theorem isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_descendsAlong_fppf :
    MorphismProperty.DescendsAlong
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have := isSeparated_inf_locallyQuasiFinite_descendsAlong_fppf.{u}
  have : IsZariskiLocalAtTarget (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FiniteType)
  have : MorphismProperty.DescendsAlong (@LocallyOfFiniteType : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    descendsAlong_fppf_of_descendsAlong_fpqc _
  MorphismProperty.DescendsAlong.inf

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The atlas clause at the property of Stacks 02W8 -/

/-- **Stacks 03I2 for the atlas clause of the algebraic-space property**, from effective descent
at the property of Stacks 02W8. Assume effective descent along surjective étale morphisms of the
big fppf site of `S` for the separated, locally quasi-finite morphisms which are locally of
finite type. Let `f : X ⟶ Y` be a morphism of presheaves with `X` and `Y` sheaves, and let `g`
be a surjective étale chart of `Y` along which the base change of `f` is a separated, locally
quasi-finite, locally of finite type, surjective and étale morphism of schemes. Then `f` is
representable, surjective and étale.

This is `AlgebraicGeometry.Space.presheaf_surjective_and_etale_of_surjectiveEtaleChart` with the
descent hypothesis taken at the property which Stacks 02W8 actually descends; the extra
locally-of-finite-type clause costs nothing where the hypothesis is used, since the base change
of the chart of Stacks 0265 along a chart of its target is the relation of an étale equivalence
relation, which is étale and hence locally of finite type. -/
theorem presheaf_surjective_and_etale_of_locallyOfFiniteType_chart
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u}))
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hYs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y) {f : X ⟶ Y}
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hV : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g))
    (hVs : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g))
    (hVe : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)) :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f :=
  have _hsurj := surjective_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  have _hetale := etale_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  have _hbc :=
    isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_isStableUnderBaseChange.{u}
  have _hri : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have _hrie : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  ⟨presheaf_of_surjectiveEtaleChart_of_descent hdesc hX hYs hs he hV hVs,
    presheaf_of_surjectiveEtaleChart_of_descent hdesc hX hYs hs he hV hVe⟩

end Space

end AlgebraicGeometry

end
