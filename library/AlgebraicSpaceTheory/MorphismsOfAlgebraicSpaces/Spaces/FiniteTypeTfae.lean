/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Characterization
public import SchemeTheory.Descent.EtaleLocal.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.Categories.Pullback
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange

/-!
# Local finite type of a morphism of algebraic spaces is étale local

Tag 040Y is a nine-way equivalence for a morphism `f : X ⟶ Y` of algebraic spaces over a
scheme `S`. Six of the nine conditions are compared here with the first: `f` is locally of finite
type (1);
the base change of `f` to every scheme over `Y` is locally of finite type (3); the base
change of `f` to *one* surjective étale scheme over `Y` is locally of finite type (5); the
composite of `f` with *one* surjective étale chart of `X` is locally of finite type (6); the
scheme morphism induced in every commuting square of étale charts is locally of finite type
(7); and the same for *one* such square whose chart of the source is surjective (8).

## Main definitions

No new definitions are introduced.

## Main results

* `AlgebraicGeometry.Space.isFiniteTypeAt_of_isLocallyOfFiniteType'` of
  `StacksFrontier.AlgebraicGeometry.Spaces.QuasiFiniteAtPoint`, re-exported here, is the
  implication from condition (1) to condition (2).
* `AlgebraicGeometry.Space.locallyOfFiniteType_of_etale_square` and
  `AlgebraicGeometry.Space.locallyOfFiniteType_of_surjective_etale_square` are the two
  scheme-level consequences of étale locality of local finite type on which the equivalences
  rest.

## Implementation notes

`AlgebraicGeometry.Space.IsLocallyOfFiniteType` is literally condition (7), the
every-étale-chart condition of Stacks 03MJ, so conditions (1) and (7) are the same
statement and their equivalence is `Iff.rfl`.

The equivalence of (1) and (8) is the content of Stacks 03MJ. It is not obtained from
`AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart`, even though the witness
of `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget` that it asks for is now available as
`AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType`: that equivalence also
asks for both the source and the target to be algebraic spaces, and (8) ⇒ (1) needs neither.
What the argument uses instead are the two square lemmas
`AlgebraicGeometry.Space.locallyOfFiniteType_of_etale_square` and
`AlgebraicGeometry.Space.locallyOfFiniteType_of_surjective_etale_square`, which are parts (c)
and (d) of Stacks 04R1 instantiated at that witness and carry no algebraicity hypothesis. So
the only algebraicity used in (8) ⇒ (1) is the representability contained in the given charts:
no hypothesis on the source or the target is needed for that direction.

Conditions (3) and (5) are compared with (8) rather than with (1) directly: the surjective
étale chart square is assembled out of a chart of the target, an atlas of the fibre product
and the universal property of the fibre product, and the fibre product is an algebraic space
by Stacks 02X2, `AlgebraicGeometry.isAlgebraicSpace_pullback`, which is why those two
equivalences carry algebraicity hypotheses on both `X` and `Y`. The forward implication
(1) ⇒ (3) is Stacks 03XH, base change of local finite type.

Condition (6) does *not* go through (8), and
`AlgebraicGeometry.Space.isLocallyOfFiniteType_of_exists_surjective_etale_source_chart`
therefore needs no algebraicity at all: an arbitrary chart square of `f` is pulled back along
the given chart `φ` of the source, which turns it into a chart square of `φ ≫ f` over the
same chart of the target, and the descent lemma removes the surjective étale morphism that
appears in front of the morphism of the site. Algebraicity of `X` and `Y` re-enters only in
the forward implication (1) ⇒ (6), which uses an atlas of `X` together with Stacks 06LT and
the composition of Stacks 03XG.

Condition (4) — the same as (3) for affine schemes over `Y` — condition (9), the Zariski
form, and the converse (2) ⇒ (1) are not treated in this file. They are proved in
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType`, where the complete nine-way
equivalence of Stacks 040Y is `AlgebraicGeometry.Space.isLocallyOfFiniteType_tfae`; the
equivalences here are partial forms of it, several with weaker algebraicity hypotheses.

## References

* [Stacks Project, Tag 040Y](https://stacks.math.columbia.edu/tag/040Y)
* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Tag 03XG](https://stacks.math.columbia.edu/tag/03XG)
* [Stacks Project, Tag 03XH](https://stacks.math.columbia.edu/tag/03XH)
* [Stacks Project, Tag 06LT](https://stacks.math.columbia.edu/tag/06LT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Pullbacks of presheaves on the big fppf site over `S`, supplied directly: instance search
for them now times out. -/
local instance (priority := high) hasLimit_cospan_presheaf_FiniteTypeTfae
    {Z₁ Z₂ Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : Z₁ ⟶ Z) (f : Z₂ ⟶ Z) :
    HasLimit (cospan g f) :=
  @HasLimitsOfShape.has_limit _ _ _ _ functorCategoryHasLimitsOfShape _

/-! ### Two consequences of étale locality of local finite type -/

/-- Local finite type passes to the morphism induced in a commuting square of étale
morphisms of schemes over a morphism which is locally of finite type.

This is part (c) of the every-étale-diagram characterization of Stacks 04R1, instantiated at
`AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType`. -/
theorem locallyOfFiniteType_of_etale_square {X₀ Y₀ U V : Scheme.{u}}
    {f : X₀ ⟶ Y₀} {a : U ⟶ X₀} {b : V ⟶ Y₀} {k : U ⟶ V}
    (ha : Etale a) (hb : Etale b) (hcomm : k ≫ b = a ≫ f)
    (hf : LocallyOfFiniteType f) : LocallyOfFiniteType k :=
  (IsEtaleLocalOnSourceAndTarget.iff_forall_etale_diagrams f
    isEtaleLocalOnSourceAndTarget_locallyOfFiniteType).mp hf a b k ha hb hcomm

/-- Local finite type descends from the morphism induced in a commuting square of étale
morphisms of schemes whose morphism of sources is in addition surjective.

This is part (d) of the one-surjective-étale-diagram characterization of Stacks 04R1,
instantiated at `AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType`. -/
theorem locallyOfFiniteType_of_surjective_etale_square {X₀ Y₀ U V : Scheme.{u}}
    {f : X₀ ⟶ Y₀} {a : U ⟶ X₀} {b : V ⟶ Y₀} {k : U ⟶ V}
    (hsurj : Surjective a) (ha : Etale a) (hb : Etale b) (hcomm : k ≫ b = a ≫ f)
    (hk : LocallyOfFiniteType k) : LocallyOfFiniteType f :=
  (IsEtaleLocalOnSourceAndTarget.iff_exists_surjective_etale_diagram f
    isEtaleLocalOnSourceAndTarget_locallyOfFiniteType).mpr
      ⟨U, V, a, b, k, ha, hb, hsurj.surj, hcomm, hk⟩

/-! ### Conditions (7) and (8) -/

/-- If `O` satisfies a property of schemes, so does the projection `fst'` of the represented
pullback of `O` along a relatively representable `R`. -/
private theorem property_map_fst'_of_presheaf {P : MorphismProperty Scheme.{u}}
    {U₀ U' : BigFppfOver B S hS} {R : yoneda.obj U₀ ⟶ X} {O : yoneda.obj U' ⟶ X}
    (hR : yoneda.relativelyRepresentable R)
    (hO : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf O) :
    P ((BigFppfOver.toScheme B S hS).map (hR.fst' O)) :=
  hO.property R (yoneda.map (hR.snd O)) (hR.fst' O) (hR.isPullback' O).flip

/-- **Stacks 040Y, condition (8) implies condition (1).** A morphism of algebraic spaces over
`S` which is locally of finite type on one commuting square of étale charts whose chart of
the source is surjective is locally of finite type.

This is the implication of Stacks 03MJ for local finite type, carried out with the two square
lemmas of this file in place of a witness of
`AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget`. Neither the source nor the target has to
be an algebraic space: the only representability used is the one contained in the given
charts. -/
theorem isLocallyOfFiniteType_of_holdsOnSurjectiveEtaleChart {f : X ⟶ Y}
    (h : HoldsOnSurjectiveEtaleChart B S hS
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) f) :
    IsLocallyOfFiniteType B S hS f := by
  set T := BigFppfOver.toScheme B S hS with hT
  obtain ⟨U, V, a, b, k, ha, hb, haSurj, hab, hPab⟩ := h
  intro U' V' a' b' h' ha' hb' hab'
  have hw : yoneda.map (ha'.rep.fst' a) ≫ a' = yoneda.map (ha'.rep.snd a) ≫ a :=
    (ha'.rep.isPullback' a).w
  have hu₀ : Etale (T.map (ha'.rep.snd a)) := ha'.property_snd a
  have hu : Etale (T.map (ha'.rep.fst' a)) := property_map_fst'_of_presheaf B S hS ha'.rep ha
  have huSurj : Surjective (T.map (ha'.rep.fst' a)) :=
    property_map_fst'_of_presheaf B S hS ha'.rep haSurj
  have hv₀ : Etale (T.map (hb.rep.snd b')) := hb.property_snd b'
  have hv : Etale (T.map (hb.rep.fst' b')) := property_map_fst'_of_presheaf B S hS hb.rep hb'
  have hcompat : yoneda.map (ha'.rep.snd a ≫ k) ≫ b =
      yoneda.map (ha'.rep.fst' a ≫ h') ≫ b' := by
    simp only [Functor.map_comp, Category.assoc]
    rw [hab, hab', ← Category.assoc, ← Category.assoc, hw]
  have hk : hb.rep.lift' (ha'.rep.snd a ≫ k) (ha'.rep.fst' a ≫ h') hcompat ≫
      hb.rep.fst' b' = ha'.rep.snd a ≫ k := hb.rep.lift'_fst _ _ _
  have hk₀ : hb.rep.lift' (ha'.rep.snd a ≫ k) (ha'.rep.fst' a ≫ h') hcompat ≫
      hb.rep.snd b' = ha'.rep.fst' a ≫ h' := hb.rep.lift'_snd _ _ _
  have hPk : LocallyOfFiniteType (T.map (hb.rep.lift'
      (ha'.rep.snd a ≫ k) (ha'.rep.fst' a ≫ h') hcompat)) :=
    locallyOfFiniteType_of_etale_square hu₀ hv
      (by simpa only [Functor.map_comp] using congrArg T.map hk) hPab
  exact locallyOfFiniteType_of_surjective_etale_square huSurj hu hv₀
    (by simpa only [Functor.map_comp] using congrArg T.map hk₀) hPk

/-! ### Conditions (3) and (5): base changes to schemes over the target -/

/-- **Stacks 040Y, condition (1) implies condition (3).** The base change of a morphism of
algebraic spaces over `S` which is locally of finite type to any scheme over its target is
locally of finite type. This is Stacks 03XH for the cartesian square of the base change. -/
theorem isLocallyOfFiniteType_pullback_fst
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) (V : BigFppfOver B S hS)
    (g : yoneda.obj V ⟶ Y) :
    IsLocallyOfFiniteType B S hS (pullback.fst g f) :=
  IsLocallyOfFiniteType.of_isPullback B S hS (IsPullback.of_hasPullback g f) hX hY hf

end AlgebraicGeometry.Space

end
