/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/SectionsAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY
public import SchemeTheory.ConstructionsOfSchemes.TwistAwayBridge.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The comparison on twists over a standard chart, in degree-zero localizations

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings, `U(ψ) ⊆ Proj ℬ` its domain
of definition and `θ n` Tag 01MY's comparison map on the `n`-th twist. Over a standard open
`D₊(f)` of `Proj 𝒜` with `f` homogeneous, both sides of the adjoint form of `θ n` have an
algebraic description: the sections of `𝒪_{Proj 𝒜}(n)` over `D₊(f)` are the degree-zero
localization `𝒜(n)₍f₎` by
`AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeZeroToSection`, and the sections of
`𝒪_{Proj ℬ}(n)` over the image of `mapHom ⁻¹ᵁ D₊(f)` are `ℬ(n)₍ψ f₎` in the same way, because
that image is exactly `D₊(ψ f)`.

This file composes the two descriptions. The result is that the comparison on sections is, in
those coordinates, the map

`𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎`

obtained by applying `ψ` to a numerator and to a denominator: the homogeneous fraction
`m / f ^ k` of `𝒜(n)₍f₎` goes to `ψ m / (ψ f) ^ k`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistChartLocality.awayLocMap` and
  `DCAG.AlgebraicGeometry.TwistChartLocality.awayModuleMap`: the maps `A[1/f] ⟶ B[1/ψ f]`
  induced by `ψ`, on the localized ring and on the localized module.
* `DCAG.AlgebraicGeometry.TwistChartLocality.twistDegreeZeroMap`: **the algebraic map**
  `𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎`, applying `ψ` to a numerator and a denominator.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.awayModuleMap_mem`: the induced map carries
  `𝒜(t)₍f₎` into `ℬ(t)₍ψ f₎`, which is what makes `twistDegreeZeroMap` exist.

## Implementation notes

The two opens carrying the two sides are equal but not syntactically so, and the sections of
the twisting sheaves over them are therefore equal types with different spellings. The
description is consequently stated *pointwise*, as an identity between the values of the two
sections at a point of the image, which needs no transport; the identification of the opens is
recorded separately in `image_preimage_basicOpen` for the consumer that has to move a section
from one spelling to the other.

The positivity of the degree of `f` is needed only for that identification. The pointwise
description holds for every homogeneous `f`, because a point of the image of
`mapHom ⁻¹ᵁ D₊(f)` omits `ψ f` for the reason that its image point omits `f`, which is
`DCAG.AlgebraicGeometry.ProjTwistCompare.basePoint_asHomogeneousIdeal` and no more.

Every step is taken on elements rather than on morphisms. The index category of a twisting
sheaf is `Opens ↑(ProjectiveSpectrum.top 𝒜)` while that of `AlgebraicGeometry.Scheme.Modules`
is `Opens ↑(AlgebraicGeometry.Proj 𝒜)`, so a `rw` with
`DCAG.AlgebraicGeometry.ProjTwistCompare.twistSection_val` fails its motive check even with
`AlgebraicGeometry.Proj` made `implicit_reducible`; the equation is definitional and is used
through `Eq.trans` instead.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare DCAG.AlgebraicGeometry.TwistAwayBridge

namespace DCAG.AlgebraicGeometry.TwistChartLocality

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### The algebraic map `𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎` -/

/-- **The map on ordinary localizations induced by `ψ`**, `A[1/f] ⟶ B[1/ψ f]`.

This is `Localization.awayMap` of the underlying ring homomorphism, with its type ascribed so
that the denominator reads `ψ f` in the graded-homomorphism spelling rather than in the
`RingHom` one. The two spellings are definitionally equal but not syntactically so, and the
module instances downstream are found by syntactic search, so pinning the type here is what
makes every later statement elaborate. -/
public def awayLocMap (ψ : 𝒜 →+*ᵍ ℬ) (f : A) :
    Localization.Away f →+* Localization.Away (ψ f) :=
  Localization.awayMap (ψ : A →+* B) f

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The map on ordinary localizations applies `ψ` to a numerator and a denominator. -/
public theorem awayLocMap_mk (ψ : 𝒜 →+*ᵍ ℬ) (f x : A) (s : Submonoid.powers f)
    (hs : ψ (s : A) ∈ Submonoid.powers (ψ f)) :
    awayLocMap 𝒜 ℬ ψ f (Localization.mk x s) =
      Localization.mk (ψ x) ⟨ψ (s : A), hs⟩ := by
  change Localization.awayMap (ψ : A →+* B) f (Localization.mk x s) = _
  rw [Localization.mk_eq_mk', Localization.mk_eq_mk', Localization.awayMap,
    IsLocalization.Away.map, IsLocalization.map_mk']
  rfl

/-- **The degree-zero localizations map compatibly with the ordinary ones.** The ring
homomorphism `𝒜₍f₎ ⟶ ℬ₍ψ f₎` of `HomogeneousLocalization.Away.map` becomes `awayLocMap` after
passing to the ordinary localization by `HomogeneousLocalization.val`. This is the square that
makes the module map below semilinear. -/
public theorem val_awayLocMap (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (r : Away 𝒜 f) :
    (HomogeneousLocalization.Away.map ψ f r).val = awayLocMap 𝒜 ℬ ψ f r.val := by
  obtain ⟨r, rfl⟩ := HomogeneousLocalization.mk_surjective r
  change _ = Localization.awayMap (ψ : A →+* B) f _
  rw [HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk', Localization.mk_eq_mk', Localization.awayMap,
    IsLocalization.Away.map, IsLocalization.map_mk']
  rfl

/-- **The map on localized modules induced by `ψ`**, `A[1/f] ⟶ B[1/ψ f]` read with the ring as
a module over itself. It is `awayLocMap` conjugated by
`DCAG.AlgebraicGeometry.TwistAwayBridge.localizedAwayEquiv`, which identifies the localized
module with the localized ring. -/
public def awayModuleMap (ψ : 𝒜 →+*ᵍ ℬ) (f : A) :
    LocalizedModule.Away f A →+ LocalizedModule.Away (ψ f) B :=
  (localizedAwayEquiv (ψ f)).symm.toAddEquiv.toAddMonoidHom.comp
    ((awayLocMap 𝒜 ℬ ψ f).toAddMonoidHom.comp
      (localizedAwayEquiv f).toAddEquiv.toAddMonoidHom)

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The comparison of a localized module with the localized ring carries a fraction back to
the same fraction. -/
public theorem localizedAwayEquiv_symm_mk (f x : A) (s : Submonoid.powers f) :
    (localizedAwayEquiv f).symm (Localization.mk x s) = LocalizedModule.mk x s :=
  (localizedAwayEquiv f).injective
    (by rw [LinearEquiv.apply_symm_apply, localizedAwayEquiv_mk])

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The map on localized modules applies `ψ` to a numerator and a denominator. -/
public theorem awayModuleMap_mk (ψ : 𝒜 →+*ᵍ ℬ) (f x : A) (s : Submonoid.powers f)
    (hs : ψ (s : A) ∈ Submonoid.powers (ψ f)) :
    awayModuleMap 𝒜 ℬ ψ f (LocalizedModule.mk x s) =
      LocalizedModule.mk (ψ x) ⟨ψ (s : A), hs⟩ := by
  change (localizedAwayEquiv (ψ f)).symm (awayLocMap 𝒜 ℬ ψ f
    (localizedAwayEquiv f (LocalizedModule.mk x s))) = _
  rw [localizedAwayEquiv_mk, awayLocMap_mk 𝒜 ℬ ψ f x s hs, localizedAwayEquiv_symm_mk]

/-- **The map on localized modules is semilinear over `HomogeneousLocalization.Away.map`.** The
scalar action of `𝒜₍f₎` on `A[1/f]` is through `HomogeneousLocalization.val`, so this is
`val_awayLocMap` together with linearity of the two comparisons over the localized rings. -/
public theorem awayModuleMap_smul_val (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (r : Away 𝒜 f)
    (z : LocalizedModule.Away f A) :
    awayModuleMap 𝒜 ℬ ψ f (r.val • z) =
      (HomogeneousLocalization.Away.map ψ f r).val • awayModuleMap 𝒜 ℬ ψ f z := by
  change (localizedAwayEquiv (ψ f)).symm (awayLocMap 𝒜 ℬ ψ f
    (localizedAwayEquiv f (r.val • z))) = _
  rw [map_smul, smul_eq_mul, map_mul, ← val_awayLocMap, ← smul_eq_mul, map_smul]
  rfl

/-- **The map on localized modules carries `𝒜(t)₍f₎` into `ℬ(t)₍ψ f₎`.** The degree-zero part
is spanned by the fractions `x / f ^ k` with `x` homogeneous of degree `k · deg f + t`, and
`ψ` carries such a fraction to `ψ x / (ψ f) ^ k` with `ψ x` homogeneous of the same degree; the
span is respected because the map is semilinear by `awayModuleMap_smul_val`. -/
public theorem awayModuleMap_mem (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (t : ℤ)
    {z : LocalizedModule.Away (R := A) f A}
    (hz : z ∈ GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f) :
    awayModuleMap 𝒜 ℬ ψ f z ∈
      GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ t) (ψ f) := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨e, k, hfe, x, hx, rfl⟩ := hw
      rw [awayModuleMap_mk 𝒜 ℬ ψ f x _ (by rw [map_pow]; exact ⟨k, rfl⟩)]
      refine Submodule.subset_span ⟨e, k, mem_of_mem 𝒜 ℬ ψ hfe, ψ x,
        map_mem_twistGrading 𝒜 ℬ ψ t _ hx, ?_⟩
      exact congrArg (LocalizedModule.mk (ψ x)) (Subtype.ext (map_pow ψ f k))
  | zero => simpa only [map_zero] using Submodule.zero_mem _
  | add a b _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | smul r a _ ha =>
      change awayModuleMap 𝒜 ℬ ψ f (r.val • a) ∈ _
      rw [awayModuleMap_smul_val]
      exact Submodule.smul_mem _ (HomogeneousLocalization.Away.map ψ f r) ha

/-- **The algebraic map `𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎`**: applying `ψ` to a numerator and a
denominator, as an additive map between the degree-zero localizations of the twists. It is
semilinear over `HomogeneousLocalization.Away.map ψ f` by `twistDegreeZeroMap_smul`. -/
public def twistDegreeZeroMap (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (t : ℤ) :
    GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f →+
      GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ t) (ψ f) where
  toFun z := ⟨awayModuleMap 𝒜 ℬ ψ f z.1, awayModuleMap_mem 𝒜 ℬ ψ f t z.2⟩
  map_zero' := Subtype.ext (map_zero (awayModuleMap 𝒜 ℬ ψ f))
  map_add' a b := Subtype.ext (map_add (awayModuleMap 𝒜 ℬ ψ f) a.1 b.1)

/-- The algebraic map is semilinear over the ring homomorphism `𝒜₍f₎ ⟶ ℬ₍ψ f₎`. -/
public theorem twistDegreeZeroMap_smul (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (t : ℤ) (r : Away 𝒜 f)
    (z : GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f) :
    twistDegreeZeroMap 𝒜 ℬ ψ f t (r • z) =
      HomogeneousLocalization.Away.map ψ f r • twistDegreeZeroMap 𝒜 ℬ ψ f t z :=
  Subtype.ext (awayModuleMap_smul_val 𝒜 ℬ ψ f r z.1)

/-- **The algebraic map on a homogeneous fraction.** `m / f ^ k` goes to `ψ m / (ψ f) ^ k`. -/
public theorem twistDegreeZeroMap_degreeZeroFraction (ψ : 𝒜 →+*ᵍ ℬ) {f : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (t : ℤ) (k : ℕ) (m : A)
    (hm : m ∈ twistGrading (S := A) 𝒜 t (k • (d : ℤ))) :
    twistDegreeZeroMap 𝒜 ℬ ψ f t
        (degreeZeroFraction 𝒜 (twistGrading (S := A) 𝒜 t) hf k m hm) =
      degreeZeroFraction ℬ (twistGrading (S := B) ℬ t) (mem_of_mem 𝒜 ℬ ψ hf) k (ψ m)
        (map_mem_twistGrading 𝒜 ℬ ψ t _ hm) := by
  refine Subtype.ext ?_
  change awayModuleMap 𝒜 ℬ ψ f (LocalizedModule.mk m ⟨f ^ k, ⟨k, rfl⟩⟩) = _
  rw [awayModuleMap_mk 𝒜 ℬ ψ f m _ (by rw [map_pow]; exact ⟨k, rfl⟩)]
  exact congrArg (LocalizedModule.mk (ψ m)) (Subtype.ext (map_pow ψ f k))

end DCAG.AlgebraicGeometry.TwistChartLocality

end
