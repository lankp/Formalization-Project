/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralClosedImageGenericLength
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntersectionNumberComponents
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.TranscendenceDegreeBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Relative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence

/-!
# Fibres of proper morphisms and closures of points

Let $f \colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  The dimension of the
closure of a point $y$ of $Y$ is the dimension of the closure of $f(y)$ plus the transcendence
degree of $y$ over $f(y)$.  Every nonempty fibre of dimension $e$ contains a point whose
transcendence degree is $e$.

## Main results

* `DCAG.AlgebraicSpace.topologicalKrullDim_closure_singleton_eq_add`: the dimension of the
  closure of a point.
* `DCAG.AlgebraicSpace.exists_hasTranscendenceDegreeAt_dimension`: a proper algebraic space
  over a field has a point whose transcendence degree is the dimension of the space.
* `DCAG.AlgebraicSpace.hasTranscendenceDegreeAt_ptsMap_fst`: such a point of a fibre has the
  same transcendence degree as a point of the source.
* `DCAG.AlgebraicSpace.exists_ptsMap_eq_topologicalKrullDim_closure_eq`: every nonempty
  fibre contains a point whose closure has the dimension of the fibre plus that of the closure of
  its image.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma A.6.
* [Stacks] The Stacks Project, Tags 04NM, 04NQ, 04NS, 06RX and 0EDC.

## Tags

algebraic space, dimension, transcendence degree, fibre
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space TopologicalSpace

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The spectrum of a field has one point. -/
theorem subsingleton_pts_space (s : Representative X) : Subsingleton (Pts s.space) :=
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj (s.siteObject B S hS X.1)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum s.carrier))
  (pointsEquivScheme B S hS (s.siteObject B S hS X.1)).subsingleton

/-- The dimension of an integral closed subspace of a decent algebraic space is the Krull dimension
of its set of points. -/
private theorem dimension_integralClosedSubspace (hX : IsDecentSpace B S hS X.1)
    (Z : IntegralClosedSubspace B S hS X.1) {T : Set (Pts X)}
    (hT : subspacePointSet B S hS X.1 Z.subspace = T) :
    dimension B S hS Z.subspace.toFunctor Z.isClosedSubspace.1 = topologicalKrullDim T := by
  subst hT
  exact dimension_eq_topologicalKrullDim_range_of_isClosedImmersion B S hS X.2 hX
    Z.isClosedSubspace.1 Z.subspace.ι Z.isClosedSubspace.2

/-- A locally quasi-finite morphism of algebraic spaces has transcendence degree $0$ at every
point. -/
theorem hasTranscendenceDegreeAt_zero_of_isLocallyQuasiFinite {f : Y ⟶ X}
    (hf : IsLocallyQuasiFinite B S hS f.hom) (y : Pts Y) :
    HasTranscendenceDegreeAt B S hS f.hom y 0 := by
  have ht := isOpenSubspace_top Y.2
  obtain ⟨y', hy'⟩ := (bijective_pointsMap_of_isIso B S hS (⊤ : Subfunctor Y.1).ι).2 y
  refine hasTranscendenceDegreeAt_zero_of_isQuasiFiniteAt B S hS Y.2 X.2 f.hom
    ⟨⊤, ht, y', hy', ?_⟩
  exact isLocallyQuasiFinite_comp B S hS ht.1 Y.2 X.2 _ _
    (isLocallyQuasiFinite_of_isEtale B S hS Y.2 (isEtale_ι_of_isOpenSubspace ht)) hf

/-- The generic point of an integral closed subspace with set of points `closure {x}` maps to
`x`. -/
private theorem pointsMap_genericPoint_eq (hX : IsDecentSpace B S hS X.1)
    (Z : IntegralClosedSubspace B S hS X.1) {x : Pts X}
    (hZ : subspacePointSet B S hS X.1 Z.subspace = closure {x}) :
    pointsMap B S hS _ Z.subspace.ι (Z.genericPoint B S hS) = x := by
  have := t0Space_points_of_isDecentSpace B S hS X.2 hX
  refine IsGenericPoint.eq (S := closure {x}) ?_ isGenericPoint_closure
  rw [← hZ]
  exact isGenericPoint_pointsMap_genericPoint B S hS X.2 Z

/-- The inclusion of an integral closed subspace is locally quasi-finite. -/
private theorem isLocallyQuasiFinite_ι (Z : IntegralClosedSubspace B S hS X.1) :
    IsLocallyQuasiFinite B S hS Z.subspace.ι :=
  isLocallyQuasiFinite_of_isImmersion B S hS _
    (isImmersion_of_isClosedImmersion B S hS Z.isClosedSubspace.2)

/-- **The dimension of the closure of a point** (Stacks, Tag 0EDC).  Let $f \colon Y \to X$ be a
proper morphism of algebraic spaces with $X$ Noetherian and let $y$ be a point of $Y$ whose
transcendence degree over $f(y)$ is $r$.  Then
$\dim \overline{\{y\}} = \dim \overline{\{f(y)\}} + r$.  This is AxiomMath's
`AlgebraicGeometry.Space.IntegralClosedSubspace.dimension_eq_dimension_closureImage_add` for the
integral closed subspace with generic point $y$; the inclusions of the two closures are locally
quasi-finite, so they do not change the transcendence degree. -/
theorem topologicalKrullDim_closure_singleton_eq_add {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {y : Pts Y} {r : ℕ∞} (hr : HasTranscendenceDegreeAt B S hS f.hom y r) :
    topologicalKrullDim (closure ({y} : Set (Pts Y))) =
      topologicalKrullDim (closure ({ptsMap f y} : Set (Pts X))) + r := by
  have hXd := isDecentSpace_of_isNoetherianSpace hX
  have hYd := isDecentSpace_of_isNoetherianSpace
    (BaseChange.isNoetherianSpace_of_isProperHom f hX hf)
  let Z := integralClosedSubspaceOfPoints B S hS Y.2 hYd (IrreducibleCloseds.closureSingleton y)
  let W := Z.closureImage B S hS X.2 hXd f.hom
  have hZ : subspacePointSet B S hS Y.1 Z.subspace = closure {y} :=
    subspacePointSet_integralClosedSubspaceOfPoints B S hS Y.2 hYd _
  have hW : subspacePointSet B S hS X.1 W.subspace = closure {ptsMap f y} := by
    rw [IntegralClosedSubspace.subspacePointSet_closureImage, hZ,
      closure_image_closure (continuous_pointsMap B S hS f.hom), Set.image_singleton]
  have hη := pointsMap_genericPoint_eq hYd Z hZ
  let g := Z.toClosureImage B S hS X.2 hXd f.hom
  have hg : HasTranscendenceDegreeAt B S hS g (Z.genericPoint B S hS) r := by
    have h₁ := (residueFieldTranscendenceDegreeAt_eq_iff B S hS g Z.isClosedSubspace.1
      W.isClosedSubspace.1 (Z.genericPoint B S hS) _).1 rfl
    have h₂ := hasTranscendenceDegreeAt_comp B S hS Z.isClosedSubspace.1 W.isClosedSubspace.1 X.2
      g W.subspace.ι _ _ 0 h₁ (hasTranscendenceDegreeAt_zero_of_isLocallyQuasiFinite
        (f := (ObjectProperty.homMk W.subspace.ι :
          (⟨_, W.isClosedSubspace.1⟩ : AlgebraicSpaces B S hS) ⟶ X)) (isLocallyQuasiFinite_ι W) _)
    rw [Z.toClosureImage_ι B S hS X.2 hXd f.hom, add_zero,
      hasTranscendenceDegreeAt_comp_iff_of_isLocallyQuasiFinite B S hS Z.isClosedSubspace.1 Y.2 X.2
        _ _ (isLocallyQuasiFinite_ι Z), hη] at h₂
    rwa [← (residueFieldTranscendenceDegreeAt_eq_iff B S hS f.hom Y.2 X.2 y _).2 hr,
      (residueFieldTranscendenceDegreeAt_eq_iff B S hS f.hom Y.2 X.2 y _).2 h₂]
  rw [← dimension_integralClosedSubspace hYd Z hZ, ← dimension_integralClosedSubspace hXd W hW,
    Z.dimension_eq_dimension_closureImage_add B S hS Y.2 X.2 hXd hX.2.2 f.hom hf,
    (residueFieldTranscendenceDegreeAt_eq_iff B S hS g Z.isClosedSubspace.1 W.isClosedSubspace.1
      _ r).2 hg]

/-- **A point of maximal transcendence degree.**  Let $g \colon Y \to X$ be a proper morphism of
algebraic spaces with $X$ Noetherian and $\lvert X \rvert$ a single point, for example the
spectrum of a field.  If $Y$ is not empty, then $Y$ has a point whose transcendence degree over its
image is $\dim Y$: the generic point of an irreducible component of dimension $\dim Y$. -/
theorem exists_hasTranscendenceDegreeAt_dimension {g : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hg : IsProperHom g) [Subsingleton (Pts X)] [Nonempty (Pts Y)] :
    ∃ (y : Pts Y) (e : ℕ∞), HasTranscendenceDegreeAt B S hS g.hom y e ∧
      dimension B S hS Y.1 Y.2 = e := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom g hX hg
  have hYd := isDecentSpace_of_isNoetherianSpace hY
  have : NoetherianSpace (Pts Y) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS Y.1 Y.2 hY.1 hY.2.2
  have : QuasiSober (Pts Y) := quasiSober_points_of_isDecentSpace B S hS Y.2 hYd
  obtain ⟨C, hC, hmax⟩ := Set.exists_max_image (irreducibleComponents (Pts Y))
    (fun W ↦ topologicalKrullDim W) NoetherianSpace.finite_irreducibleComponents
    ⟨_, irreducibleComponent_mem_irreducibleComponents (Classical.arbitrary (Pts Y))⟩
  obtain ⟨y, hy⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  refine ⟨y, _, (residueFieldTranscendenceDegreeAt_eq_iff B S hS g.hom Y.2 X.2 y _).1 rfl, ?_⟩
  have h := topologicalKrullDim_closure_singleton_eq_add hX hg
    ((residueFieldTranscendenceDegreeAt_eq_iff B S hS g.hom Y.2 X.2 y _).1 rfl)
  have : Nonempty (closure ({ptsMap g y} : Set (Pts X))) := ⟨_, subset_closure rfl⟩
  rw [topologicalKrullDim_eq_zero_of_discreteTopology_nonempty
    (X := closure ({ptsMap g y} : Set (Pts X))), zero_add, isGenericPoint_def.1 hy] at h
  rw [← h, ← topologicalKrullDim_points_eq_dimension_of_isDecentSpace B S hS Y.2 hYd,
    topologicalKrullDim_eq_iSup_irreducibleComponents]
  exact le_antisymm (iSup₂_le hmax) (le_iSup₂_of_le C hC le_rfl)

/-- **From the fibre to the space** (Stacks, Tags 04NQ and 04NS).  Let $f \colon Y \to X$ be locally
of finite type and let $z$ be a point of the fibre $Y \times_X \operatorname{Spec}(k)$ whose
transcendence degree $e$ over the field is the dimension of the fibre.  Then the image of $z$ in $Y$
has transcendence degree $e$ over its image in $X$: it is at least $e$ because base change does
not increase transcendence degrees, and at most the relative dimension of $f$ there, which is the
dimension of the fibre at $z$. -/
theorem hasTranscendenceDegreeAt_ptsMap_fst {f : Y ⟶ X} (hf : IsLocallyOfFiniteType B S hS f.hom)
    (s : Representative X) {z : Pts (pullback f s.hom)} {e : ℕ∞}
    (hz : HasTranscendenceDegreeAt B S hS (pullback.snd f s.hom).hom z e)
    (he : dimension B S hS (pullback f s.hom).1 (pullback f s.hom).2 = e) :
    HasTranscendenceDegreeAt B S hS f.hom (ptsMap (pullback.fst f s.hom) z) e := by
  let y := ptsMap (pullback.fst f s.hom) z
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj (s.siteObject B S hS X.1)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum s.carrier))
  have sq : IsPullback (pullback.fst f s.hom).hom (pullback.snd f s.hom).hom f.hom s.hom.hom :=
    (IsPullback.of_hasPullback f s.hom).map (ObjectProperty.ι _)
  have hr := (residueFieldTranscendenceDegreeAt_eq_iff B S hS f.hom Y.2 X.2 y _).1 rfl
  obtain ⟨a, ha⟩ := exists_hasFiberLocalRingDimension B S hS Y.2 X.2 f.hom y
  obtain ⟨a', ha'⟩ := exists_hasFiberLocalRingDimension B S hS (pullback f s.hom).2 s.space.2
    (pullback.snd f s.hom).hom z
  have h₁ := transcendenceDegreeAt_le_of_isPullback B S hS sq (pullback f s.hom).2 Y.2
    s.space.2 X.2 hf z a _ a' e ha hr ha' hz
  obtain ⟨d, hd⟩ := exists_hasRelativeDimensionAt B S hS Y.2 X.2 f.hom y
  have h₂ := transcendenceDegreeAt_le_of_hasRelativeDimensionAt B S hS Y.2 X.2 f.hom hf y d _
    hd hr
  have h₃ : (d : WithBot ℕ∞) ≤ e := by
    have hd' := (hasRelativeDimensionAt_iff_of_isPullback B S hS sq Y.2 s.space.2 X.2 hf z d).1 hd
    rw [← he, ← (hasRelativeDimensionAt_iff_dimensionAtPoint_eq _ z d).1 hd']
    exact le_iSup (dimensionAtPoint B S hS _ (pullback f s.hom).2) z
  rwa [le_antisymm (h₂.trans (WithBot.coe_le_coe.1 h₃)) h₁] at hr

/-- **Lemma A.6** (`lem:appendix-generation-dimension`): a point of a fibre whose closure has the
largest possible dimension.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  Pick
$x \in |f|(|Y|)$.  Then there exists a point $y \in |Y|$ with $|f|(y) = x$ and
$\dim \overline{\{y\}} = \dim (Y \times_X \operatorname{Spec}(\kappa(x))) +
\dim \overline{\{x\}}$."

The space $Y$ is Noetherian because $f$ is proper and $X$ is Noetherian; the morphism
$\operatorname{Spec}(\kappa(x)) \to X$ is `Openness.residueRepresentative`. -/
@[paper Lan26m "lem:appendix-generation-dimension"]
theorem exists_ptsMap_eq_topologicalKrullDim_closure_eq (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : x ∈ Set.range (ptsMap f)) :
    ∃ y : Pts Y, ptsMap f y = x ∧ topologicalKrullDim (closure ({y} : Set (Pts Y))) =
      dimension B S hS (pullback f (Openness.residueRepresentative hX.2.1 x).hom).1
        (pullback f (Openness.residueRepresentative hX.2.1 x).hom).2 +
      topologicalKrullDim (closure ({x} : Set (Pts X))) := by
  let s := Openness.residueRepresentative hX.2.1 x
  have hs : s.point = x := Openness.residueRepresentative_represents hX.2.1 x
  have := subsingleton_pts_space s
  have : Nonempty (Pts (pullback f s.hom)) := by
    obtain ⟨y, hy⟩ := hx
    let t : Pts s.space :=
      (pointsEquivScheme B S hS (s.siteObject B S hS X.1)).symm (⊥ : PrimeSpectrum s.carrier)
    obtain ⟨z, -⟩ := exists_points_of_isPullback B S hS
      ((IsPullback.of_hasPullback f s.hom).map (ObjectProperty.ι _)) y t
      (hy.trans (hs.symm.trans (BaseChange.ptsMap_hom_eq s t).symm))
    exact ⟨z⟩
  obtain ⟨z, e, hz, he⟩ := exists_hasTranscendenceDegreeAt_dimension
    (BaseChange.isNoetherianSpace_space s) (BaseChange.isProperHom_snd (f₂ := s.hom) hf)
  have hzx : ptsMap f (ptsMap (pullback.fst f s.hom) z) = x := by
    rw [← BaseChange.ptsMap_comp_apply, pullback.condition, BaseChange.ptsMap_comp_apply,
      BaseChange.ptsMap_hom_eq, hs]
  refine ⟨_, hzx, ?_⟩
  rw [topologicalKrullDim_closure_singleton_eq_add hX hf
    (hasTranscendenceDegreeAt_ptsMap_fst hf.2.1.1 s hz he), hzx, he, add_comm]

end DCAG.AlgebraicSpace
