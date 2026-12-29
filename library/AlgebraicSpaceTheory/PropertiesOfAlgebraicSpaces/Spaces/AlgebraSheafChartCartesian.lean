/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlgebraSheafChartCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.Adjunction
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SetTheory.OpenCover
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Sites.Limits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartLocalRingSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts

/-!
# The chart transition of an algebra sheaf is cartesian on affine opens

`StacksFrontier.AlgebraicGeometry.Spaces.AlgebraSheafChartTransition` builds the transition
comparison `𝒜|_V ⟶ (chartSchemeMap g)_* 𝒜|_W` of the chart restrictions of a sheaf of
`𝒪_X`-algebras along a morphism `g : W ⟶ V` of étale scheme charts of an algebraic space `X`,
and `StacksFrontier.AlgebraicGeometry.Spaces.AlgebraSheafChartCocycle` the two cocycle laws of
that family.  Both record what is still missing before a glueing datum can be assembled: the
comparison is only a *morphism*, and nothing says it is cartesian.

This file supplies the cartesianness **on sections, over an affine Zariski open with affine
preimage**: there the sections of `𝒜|_W` over the preimage of the open are the base change of
the sections of `𝒜|_V` over it, along the restriction map of regular functions.  What is
supplied is the local content of the missing statement, not the global one; see the
implementation notes for exactly what remains.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.bijective_sectionsBaseChange_of_isQuasicoherent`: **a
  quasi-coherent sheaf of `𝒪_F`-algebras is cartesian on affine charts** — for a morphism of
  affine étale charts of `F` the base change comparison
  `𝒪_F(V) ⊗_{𝒪_F(U)} 𝒜(U) ⟶ 𝒜(V)` of
  `AlgebraicGeometry.Space.sectionsBaseChange` on the algebra's own sections is bijective.
* `AlgebraicGeometry.Space.AlgebraSheaf.sectionsBaseChange_tmul_eq`: on a pure tensor the
  comparison is `b ⊗ x ↦ 𝒜(b) · x|_V`, written with the structure-algebra map and the
  multiplication of the algebra rather than with a scalar action.
* `AlgebraicGeometry.Space.AlgebraSheaf.sectionsBaseChange_tmul_mul_tmul`: the comparison is
  **multiplicative on pure tensors**, so the bijection of the preceding result identifies
  `𝒜(V)` with the base change of `𝒜(U)` *as an algebra* and not merely as a module.

## Implementation notes

**The bridge is the underlying module, and it is the identity on sections.**  Quasi-coherence of
an algebra sheaf is by definition quasi-coherence of
`AlgebraicGeometry.Space.AlgebraSheaf.underlyingModule`, whose sections over a chart *are* the
algebra's sections and whose scalar action is multiplication by the image of the
structure-algebra map.  So the cartesianness statement for the algebra is the module statement
`AlgebraicGeometry.Space.bijective_sectionsBaseChange_of_isQuasicoherentOnSite_anyUniverse` at
that module, with no transport; and the identification of the comparison with the algebra-level
base change map is an equality of terms.  This is the same bridge that
`AlgebraicGeometry.Space.AlgebraSheaf.underlyingModule_restrictToChartScheme` provides for
quasi-coherence of the chart restriction, used here one level down, on sections rather than on
sheaves.

**Why the transition appears only through its section maps.**  By
`AlgebraicGeometry.Space.AlgebraSheaf.restrictToChartSchemeTransition_app` the section map of
the transition over a Zariski open `O` of the larger chart is the restriction map of `𝒜` along
the morphism of étale charts `AlgebraicGeometry.Space.chartOpensRestrict`, on the nose, so the
base change comparison at that chart morphism is literally the base change of the transition's
section map.  That is what makes this file short.

**What is *not* proved here, and what it would take.**  The statement a descent datum for
Stacks 081V consumes is that the *inverse-image transpose* of the transition is an isomorphism
of sheaves of algebras on `chartScheme W`, which is strictly more than the family of section
bijections proved here.  Three separate inputs are missing, and none of them is formal.

* **The affine-local criterion.**  The opens of `chartScheme W` over which a bijection is
  available here are those of the form `O' ⊆ (chartSchemeMap g)⁻¹ O` with `O` affine in
  `chartScheme V` and `O'` affine, and they cover `chartScheme W`
  (`AlgebraicGeometry.Space.exists_isAffine_le_preimage`).  What is missing is the passage from
  bijectivity on such a family to invertibility of a morphism of sheaves whose source is a
  sheafification, which is the next item.
* **The sections of the algebra pullback.**  `DCAG.AffineAlgebraEquivalence.algebraPullback`
  is the pushout of sheaves of rings along `g⁻¹𝒪_V ⟶ 𝒪_W`, i.e. a *sheafification* of the
  objectwise tensor product; its sections over an open are therefore not the tensor product of
  sections, and identifying them needs exactly the step recorded as open in the implementation
  notes of
  `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/AffineDegreeZero/AlgebraPushout.lean`.
  Its `DCAG.SheafOfModules.AlgebraPushout.extendScalarsComparison` now carries a
  `CategoryTheory.IsIso`, `DCAG.SheafOfModules.AlgebraPushout.isIso_extendScalarsComparison`;
  what the identification of sections still needs from that file is recorded there.
* **The module-level comparison.**  One level down the mate computation this called for is
  done.  `AlgebraicGeometry.Space.restrictToChartSchemePullbackComparison` is still a bare
  morphism and `AlgebraicGeometry.Space.nonempty_pullback_restrictToChartScheme` still produces
  *some* isomorphism between its source and target without saying it is that morphism, but the
  canonical comparison is no longer opaque: the transposes through the Zariski sheafification
  adjunction and through
  `AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction` are computed on sections in
  `StacksFrontier/AlgebraicGeometry/Spaces/ChartModuleRestrictionComparisonSections.lean`, whose
  `AlgebraicGeometry.Space.restrictToChartSchemePullbackComparison_app_pullbackSection_toSheafify`
  identifies the comparison, on a pulled-back section, with the restriction map of the module
  along the induced morphism of étale charts.  What is left of this point is therefore only the
  first one: carrying the bijectivity of
  `AlgebraicGeometry.Space.sectionsBaseChange` over to the rings of regular functions on the two
  affine opens, which are isomorphic to the chart rings it is stated over but not equal to them.

**Invertibility of the chart restriction comparison is not Stacks 03M0.**  Stacks 03M0 is the
lemma characterizing quasi-coherence of a module on an algebraic space by its restrictions to
étale charts, registered as such on
`AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_over_of_isSurjective`,
`AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_forall_affine_over` and
`AlgebraicGeometry.Space.isQuasicoherentOnSite_etaleModulePullback_iff`; its affine clause (4)
in the chart-scheme reading, for *algebras*, is proved unconditionally as
`AlgebraicGeometry.Space.AlgebraSheaf.isQuasicoherent_restrictToChartScheme`.  The invertibility
of the comparison is the cartesianness of Descent, Proposition 03DX together with the
identification of the chart restriction with an inverse image, Stacks 03LY.
Nothing here is registered as 03M0, 03DX or 03LY.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u m

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### A morphism of charts restricted to an open inside a preimage -/

namespace AlgebraSheaf

/-! ### The base change comparison on the sections of an algebra sheaf -/

/-- **The base change comparison of an algebra sheaf, on a pure tensor.**  Over a morphism
`f : V ⟶ U` of étale charts of `F` the comparison
`AlgebraicGeometry.Space.sectionsBaseChange` of the underlying module carries `b ⊗ x` to the
product, in the algebra of sections over `V`, of the image of `b` under the structure-algebra
map and the restriction of `x`.

This is an equality of terms: the scalar action on the sections of the underlying module *is*
multiplication by the image of the structure-algebra map.  The product is on the left so that
it is the product of the algebra of sections, rather than one the sections of the underlying
module would have to be given. -/
theorem sectionsBaseChange_tmul_eq (A : AlgebraSheaf.{u, m} B S hS F hF)
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (b : (structureSheaf B S hS F hF).obj.obj (op V)) (x : A.right.obj.obj (op U)) :
    letI := chartAlgebra (hF := hF) f
    A.algebraMap (op V) b * A.right.obj.map f.op x =
      sectionsBaseChange A.underlyingModule f (TensorProduct.tmul _ b x) :=
  rfl

/-- **The base change comparison of an algebra sheaf is multiplicative on pure tensors.**  So
where the comparison is bijective it identifies the sections over the smaller chart with the
base change of the sections over the larger one *as an algebra*, and not only as a module: the
ring structure of a base change is determined by its values on pure tensors.

Both sides are written through
`AlgebraicGeometry.Space.AlgebraSheaf.sectionsBaseChange_tmul_eq`, so that the multiplications
are those of the algebras of sections. -/
theorem sectionsBaseChange_tmul_mul_tmul (A : AlgebraSheaf.{u, m} B S hS F hF)
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (b b' : (structureSheaf B S hS F hF).obj.obj (op V))
    (x x' : A.right.obj.obj (op U)) :
    letI := chartAlgebra (hF := hF) f
    A.algebraMap (op V) b * A.right.obj.map f.op x *
        (A.algebraMap (op V) b' * A.right.obj.map f.op x') =
      sectionsBaseChange A.underlyingModule f (TensorProduct.tmul _ (b * b') (x * x')) := by
  let := chartAlgebra (hF := hF) f
  rw [← sectionsBaseChange_tmul_eq A f (b * b') (x * x'), map_mul, map_mul]
  ring

/-- **A quasi-coherent sheaf of `𝒪_F`-algebras is cartesian on affine charts.**  For a morphism
`f : V ⟶ U` of affine étale charts of `F` the base change comparison
`𝒪_F(V) ⊗_{𝒪_F(U)} 𝒜(U) ⟶ 𝒜(V)` on the algebra's own sections is bijective.

Quasi-coherence of an algebra sheaf is quasi-coherence of its underlying module, whose sections
are the algebra's sections, so this is the forward implication of Descent, Proposition 03DX for
the small étale site of `F` —
`AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite_anyUniverse` — read
at that module, with no transport in the way.  By
`AlgebraicGeometry.Space.AlgebraSheaf.sectionsBaseChange_tmul_mul_tmul` the bijection is
multiplicative, so it is an identification of algebras. -/
theorem bijective_sectionsBaseChange_of_isQuasicoherent
    (A : AlgebraSheaf.{u, m} B S hS F hF) (hA : A.IsQuasicoherent)
    {U V : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (f : V ⟶ U) :
    Function.Bijective (sectionsBaseChange A.underlyingModule f) :=
  bijective_sectionsBaseChange_of_isQuasicoherentOnSite_anyUniverse B S hS F hF
    A.underlyingModule hA hU hV f

end AlgebraSheaf

end AlgebraicGeometry.Space

end
