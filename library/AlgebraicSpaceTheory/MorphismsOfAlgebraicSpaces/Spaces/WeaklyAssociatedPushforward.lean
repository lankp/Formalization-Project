/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.MoreOnAlgebra.ExtendScalars.IndependentUniverses
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated

/-!
# Weakly associated points of a direct image on algebraic spaces

Let `f : X ⟶ Y` be a quasi-compact morphism of algebraic spaces over a scheme `S` of a big
fppf site `B`, let `F` be a quasi-coherent `𝒪_X`-module and let `y` be a point of `Y` outside
the image of `|f|`.  Stacks 0CUQ asserts that `y` is then not weakly associated to the direct
image `f_*F`.

The argument of the source is followed step by step, with its last citation — Stacks 0CU2, that
along an *affine* morphism `g` every weakly associated point of `g_*H` is the image of one of
`H` — carried as an explicit hypothesis.  Everything else is discharged here:

* an affine étale chart `V` of `Y` through `y` exists
  (`AlgebraicGeometry.Space.exists_affine_etale_chart_at_point`), which is the source's "we may
  and do assume `Y` is an affine scheme";
* weak association is detected by étale restriction (Stacks 0CUU), and étale restriction of a
  direct image is the direct image of the étale restriction along the base change
  (Stacks 03LX), so the question moves to the base change `f' : X ×_Y V ⟶ V`;
* that base change has quasi-compact source, so it admits an affine surjective étale chart
  `U` (Stacks 03H6), and `U ⟶ V` is a morphism of affine schemes of the site, hence an affine
  morphism of algebraic spaces (Stacks 03WF);
* restriction of modules along a *surjective* étale morphism is faithful, so the unit
  `F ⟶ i_*i^*F` of the Stacks 03LU adjunction is a monomorphism and, the direct image being a
  right adjoint, `f'_*F' ⟶ (U ⟶ V)_*(F'|_U)` is a monomorphism as well.  This is the source's
  inclusion `f_*F ⊂ g_*(F|_U)`;
* Stacks 0CTZ carries weakly associated points along that monomorphism.

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardChartComparison` is the comparison
  `f_*F ⟶ (i ≫ f)_*(i^*F)` attached to a morphism `i` into the source of `f`.

## Main results

* `AlgebraicGeometry.Space.injective_val_map_of_etale_surjective`: restriction of sections of
  an `𝒪_X`-module along a surjective étale morphism of étale charts is injective.
* `AlgebraicGeometry.Space.faithful_etaleModulePullback` and
  `AlgebraicGeometry.Space.faithful_modulePullback`: étale restriction, and hence the pullback
  of modules of Stacks 03LU, along a surjective étale morphism from a scheme is faithful.
* `AlgebraicGeometry.Space.isAffineHom_yoneda_map`: a morphism of objects of the big fppf site
  with affine underlying schemes is an affine morphism of algebraic spaces.

## Implementation notes

Stacks 0CU2 is not proved in this file, because its proof imports it:
`AlgebraicGeometry.Space.affinePushforwardWeaklyAssociatedImage` in
`StacksFrontier/AlgebraicGeometry/Divisors/MorphismWeaklyAssociated/SpaceAffinePushforward.lean`
reduces it to the case of a target represented by an affine scheme of the site, and
`AlgebraicGeometry.Space.weaklyAssociatedPoints_modulePushforward_subset_image_of_isAffineHom` in
`StacksFrontier/AlgebraicGeometry/Divisors/MorphismWeaklyAssociated/SpaceAffineDirectImage.lean`
proves it with nothing assumed.  Supplying it as the hypothesis `h0CU2` below gives Stacks 0CUQ
unconditionally, as `AlgebraicGeometry.Space.not_isWeaklyAssociatedPoint_modulePushforward` in
the file `SpacePushforwardWeaklyAssociatedRange.lean` of
`StacksFrontier/AlgebraicGeometry/Divisors/MorphismWeaklyAssociated`.

Two hypotheses of the source are *not* assumed.  Quasi-separatedness of `f` is unused: the
source needs it only to know that `f_*F` is quasi-coherent (Stacks 03M9), and the argument
below never uses that — `AlgebraicGeometry.Space.IsWeaklyAssociatedPoint` is defined for an
arbitrary `𝒪_X`-module, so the statement is well posed without it.  **No `@[stacks 03M9]`
attribute is carried and no part of Stacks 03M9 is used.**  Quasi-coherence of `F` itself *is*
assumed, because Stacks 0CU2 assumes it; it is passed as an explicit argument rather than an
instance so that the quasi-coherence of the pullbacks of `F` produced along the way, which is
`AlgebraicGeometry.Space.isQuasicoherentOnSite_etaleModulePullback`, can be handed over
explicitly too.

The module universe is the universe `u` of the structure rings.  That is forced twice over:
`AlgebraicGeometry.Space.modulePushforward` exists only there, and the abelian structure used
to turn a monomorphism into a short exact sequence is available only there.  Étale restriction
is faithful at every module universe, and
`AlgebraicGeometry.Space.injective_val_map_of_etale_surjective` and
`AlgebraicGeometry.Space.faithful_etaleModulePullback` are stated at a free one.

The base change of `f` along the chart is the presheaf fibre product of Stacks 02X2, which is
an honest algebraic space, so no localization of the spaces-étale site intervenes and the
obstruction recorded in the implementation notes of
`MorphismsOfAlgebraicSpaces/Spaces/QuasicoherentPushforwardReduction.lean` — that the
Stacks 04CF restriction of `f_*F` to a chart is a direct image on a *slice* of the
spaces-étale site rather than on the small étale site of an algebraic space — does not arise:
Stacks 03LX for the ordinary direct image,
`AlgebraicGeometry.Space.modulePushforwardEtaleBaseChangeIso`, already compares the two
functors `AlgebraicGeometry.Space.modulePushforward` of the two edges of the cartesian square.

## References

* [Stacks Project, Tag 0CUQ](https://stacks.math.columbia.edu/tag/0CUQ)
* [Stacks Project, Tag 0CU2](https://stacks.math.columbia.edu/tag/0CU2)
* [Stacks Project, Tag 0CUU](https://stacks.math.columbia.edu/tag/0CUU)
* [Stacks Project, Tag 0CTZ](https://stacks.math.columbia.edu/tag/0CTZ)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Faithfulness of étale restriction along a surjective étale morphism -/

/-- Restriction of sections of an `𝒪_X`-module along a morphism of étale charts whose
underlying morphism of schemes is surjective and étale is injective: such a morphism generates
a covering sieve of its target, and a sheaf is separated for a covering sieve. -/
theorem injective_val_map_of_etale_surjective (X : AlgebraicSpaces B S hS)
    (G : Modules.{u, m} B S hS X.1 X.2) {V W : SmallEtale B S hS X.1} (k : W ⟶ V)
    (hk : Etale ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).map k))
    (hs : Surjective ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).map k)) :
    Function.Injective (G.val.map k.op) := by
  have hpre : Presieve.singleton k ∈ SmallEtale.precoverage B S hS X.1 V := by
    rw [SmallEtale.precoverage_eq_comap, Precoverage.mem_comap_iff, Presieve.map_singleton]
    exact B.singleton_mem_etalePrecoverage _ hs hk
  have hcov : Sieve.generate (Presieve.singleton k) ∈ SmallEtale.topology B S hS X.1 V :=
    Precoverage.generate_mem_toGrothendieck hpre
  intro x y h
  refine G.isSheaf.isSeparated V _ hcov x y ?_
  rintro Z f hf
  obtain ⟨T, c, d, hd, rfl⟩ := hf
  cases hd
  have h2 : G.val.presheaf.map k.op x = G.val.presheaf.map k.op y := h
  have hmap : G.val.presheaf.map (c ≫ k).op
      = G.val.presheaf.map k.op ≫ G.val.presheaf.map c.op :=
    G.val.presheaf.map_comp k.op c.op
  have e : ∀ z, G.val.presheaf.map (c ≫ k).op z
      = G.val.presheaf.map c.op (G.val.presheaf.map k.op z) := fun z =>
    (ConcreteCategory.congr_hom hmap z).trans (CategoryTheory.comp_apply _ _ z)
  exact (e x).trans
    ((congrArg (fun z => G.val.presheaf.map c.op z) h2).trans (e y).symm)

/-- **Étale restriction along a surjective étale chart is faithful.**  Let `i : U ⟶ X` be a
surjective étale morphism of algebraic spaces whose source is the algebraic space of a scheme
of the site.  Then restricting `𝒪_X`-modules to the étale charts of `U` is a faithful functor.

Two morphisms with equal restrictions agree over every étale chart `V` of `X`, because the
projection of `U ×_X V` to `V` is a chart of `X` in the image of
`AlgebraicGeometry.Space.smallEtalePostcomp` whose underlying morphism of schemes is surjective
and étale, so `AlgebraicGeometry.Space.injective_val_map_of_etale_surjective` applies. -/
theorem faithful_etaleModulePullback {X : AlgebraicSpaces B S hS}
    (U : BigFppfOver B S hS) (i : schemeSpace U ⟶ X) (hi : IsEtale B S hS i.hom)
    (hs : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf i.hom) :
    (etaleModulePullback.{u, m} B S hS i hi).Faithful := by
  let T := BigFppfOver.toScheme B S hS
  let P := MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u}) T
  have hi' : P.presheaf i.hom := (isEtale_iff_presheaf_of_yoneda B S hS i.hom).1 hi
  constructor
  intro F G a b hab
  ext V s
  let r := hs.rep
  let p := r.fst' V.unop.1.hom
  let q := r.snd V.unop.1.hom
  have sq := r.isPullback' V.unop.1.hom
  have hp : P p := V.unop.2.property i.hom (yoneda.map q) p sq.flip
  have hq : Etale (T.map q) := hi'.property V.unop.1.hom (yoneda.map p) q sq
  have hqs : Surjective (T.map q) := hs.property V.unop.1.hom (yoneda.map p) q sq
  let W : SmallEtale B S hS (schemeSpace U).1 :=
    ⟨CostructuredArrow.mk (yoneda.map p), (presheaf_yoneda_map_etale_iff B S hS p).2 hp⟩
  let L := smallEtalePostcomp B S hS i hi
  let k : L.obj W ⟶ V.unop := ⟨CostructuredArrow.homMk q sq.w.symm⟩
  apply injective_val_map_of_etale_surjective B S hS X G k hq hqs
  refine (PresheafOfModules.naturality_apply a.val k.op s).symm.trans
    (Eq.trans ?_ (PresheafOfModules.naturality_apply b.val k.op s))
  exact congrArg (fun t => t.val.app (.op W) (F.val.map k.op s)) hab

/-! ### The inclusion of a direct image into the direct image over a chart -/

/-- **The pullback of modules along a surjective étale chart is faithful.**  This is
`AlgebraicGeometry.Space.faithful_etaleModulePullback` transported along Stacks Equation 03LW,
the identification of the pullback of Stacks 03LU with étale restriction. -/
theorem faithful_modulePullback {X : AlgebraicSpaces B S hS}
    (U : BigFppfOver B S hS) (i : schemeSpace U ⟶ X) (hi : IsEtale B S hS i.hom)
    (hs : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf i.hom) :
    (modulePullback B S hS i).Faithful :=
  have := faithful_etaleModulePullback.{u, u} B S hS U i hi hs
  Functor.Faithful.of_iso (modulePullbackIsoEtaleModulePullback B S hS i hi).symm

/-! ### A morphism of affine objects of the site is an affine morphism of spaces -/

/-- **A morphism of affine objects of the site is an affine morphism of algebraic spaces.**
Every base change of it to an affine scheme of the site is the fibre product in the site, whose
underlying scheme is the fibre product of the underlying schemes and hence affine. -/
theorem isAffineHom_yoneda_map {U V : BigFppfOver B S hS} (f : U ⟶ V)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    IsAffineHom B S hS (yoneda.map f) := by
  let T := BigFppfOver.toScheme B S hS
  have hiso : ObjectProperty.IsClosedUnderIsomorphisms
      (fun X : Scheme.{u} => X.size < B.cutoff) :=
    ⟨fun e h => (Scheme.size_congr e) ▸ h⟩
  have hlim : ObjectProperty.IsClosedUnderLimitsOfShape
      (fun X : Scheme.{u} => X.size < B.cutoff) WalkingCospan := .mk' (by
    rintro _ ⟨D, hD⟩
    rw [Scheme.size_congr (HasLimit.isoOfNatIso (diagramIsoCospan D))]
    exact Scheme.size_pullback_lt _ _ (hD .left) (hD .right))
  let : HasPullbacks B.Schemes := inferInstance
  let : HasPullbacks (BigFppfOver B S hS) := inferInstance
  let : PreservesLimitsOfShape WalkingCospan T := by
    apply comp_preservesLimitsOfShape
  intro Z g
  let g' : Z.1 ⟶ V := yoneda.preimage g
  have hg : yoneda.map g' = g := yoneda.map_preimage g
  have hZ : IsAffine (T.obj Z.1) := Z.2
  have hW : IsAffineOver B S hS (pullback f g') :=
    IsAffine.of_isIso (PreservesPullback.iso T f g').hom
  refine ⟨⟨pullback f g', hW⟩, yoneda.map (pullback.fst f g'),
    pullback.snd f g', ?_⟩
  rw [← hg]
  exact (IsPullback.of_hasPullback f g').map yoneda

/-! ### Quasi-compactness of a representable algebraic space -/

/-- A scheme of the site with compact underlying space is a quasi-compact algebraic space:
the identity is a surjective étale chart. -/
theorem isQuasiCompactSpace_yoneda_of_compactSpace (V : BigFppfOver B S hS)
    (hV : CompactSpace ((BigFppfOver.toScheme B S hS).obj V)) :
    IsQuasiCompactSpace B S hS (yoneda.obj V) := by
  refine ⟨V, 𝟙 _, hV, ?_, ?_⟩
  · rw [show (𝟙 (yoneda.obj V)) = yoneda.map (𝟙 V) from (yoneda.map_id V).symm]
    exact (presheaf_yoneda_map_iff B S hS
      (P := @AlgebraicGeometry.Surjective.{u}) inferInstance (𝟙 V)).2
      (by rw [CategoryTheory.Functor.map_id]; infer_instance)
  · intro W c hc
    simpa using hc

end AlgebraicGeometry.Space

end
