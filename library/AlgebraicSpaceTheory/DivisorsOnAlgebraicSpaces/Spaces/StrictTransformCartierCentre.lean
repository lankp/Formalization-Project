/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformCartierCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalChartScheme
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformComparisonOffExceptional
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties

/-!
# The inverse image of the centre on the strict transform

Let `b : A' ⟶ A` be the blowup of `A` in `Z`, and `f : X ⟶ A` a morphism.  The inverse image of `Z`
on the strict transform of `X` is an effective Cartier divisor.  This holds for every locally
principal closed subspace `T` of a space `W` and the closed subspace of `W` whose ideal consists of
the functions supported on `T`.

## Main results

* `AlgebraicGeometry.Space.isPullbackDefined_ι_of_definingIdealSheaf_eq_supportedSections`: the
  statement for `T ⊆ W`.
* `AlgebraicGeometry.Space.isPullbackDefined_strictTransform_of_isBlowupAlong`: the statement for
  the strict transform.

## References

* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `φ` be a surjective ring homomorphism whose kernel consists of the elements annihilated by a
power of `a`.  Then `φ a` is regular. -/
theorem isRegular_map_of_ker_eq_torsion {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (hφ : Function.Surjective φ) (a : R)
    (h : ∀ s, s ∈ RingHom.ker φ ↔ ∃ n : ℕ, a ^ n * s = 0) : _root_.IsRegular (φ a) := by
  have hcancel : ∀ t, φ a * t = 0 → t = 0 := by
    intro t ht
    obtain ⟨s, rfl⟩ := hφ t
    obtain ⟨n, hn⟩ := (h (a * s)).1 (by rwa [RingHom.mem_ker, map_mul])
    exact RingHom.mem_ker.mp ((h s).2 ⟨n + 1, by rwa [pow_succ, mul_assoc]⟩)
  exact isRegular_iff_eq_zero_of_mul.mpr ⟨hcancel, fun t ht ↦ hcancel t (mul_comm t _ ▸ ht)⟩

/-- Let the ideal of `W'` consist of the functions on `W` supported on `T`, and let `a` generate the
ideal of `T` on an affine étale chart `V`.  Then the ideal of `W'` on `V` consists of the functions
annihilated by a power of `a`. -/
theorem mem_definingIdealAt_iff_exists_pow_mul_eq_zero
    (W : AlgebraicSpaces B S hS) (T W' : ClosedSubspaces B S hS W.1)
    (hW' : definingIdealSheaf B S hS W W' =
      supportedSectionsSubmodule B S hS W.1 W.2
        (Set.range (pointsMap B S hS T.1.toFunctor T.1.ι))
        (SheafOfModules.unit (structureRingSheaf B S hS W)))
    (V : SmallEtale B S hS W.1) (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left))
    (a : Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤))
    (ha : definingIdealAt B S hS W T (op V) = Ideal.span {a})
    (s : Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤)) :
    s ∈ definingIdealAt B S hS W W' (op V) ↔ ∃ n : ℕ, a ^ n * s = 0 := by
  have h : definingIdealAt B S hS W W' (op V) =
      (supportedSectionsSubmodule B S hS W.1 W.2
        (Set.range (pointsMap B S hS T.1.toFunctor T.1.ι))
        (SheafOfModules.unit (structureRingSheaf B S hS W))).toSubmodule.obj (op V) :=
    congrArg (fun N : (SheafOfModules.unit (structureRingSheaf B S hS W)).Submodule ↦
      N.toSubmodule.obj (op V)) hW'
  rw [h]
  exact (mem_supportedSectionsSubmodule_iff_mem_primaryComponent B S hS W T
    (SheafOfModules.unit (structureRingSheaf B S hS W))
    (SheafOfModules.isQuasicoherentOnSite_unit _) V hV a ha s).trans
    (mem_primaryComponent_span_singleton_iff a s)

/-- Let the ideal of `W'` consist of the functions on `W` supported on `T`, and let `a` generate the
ideal of `T` on an affine étale chart `V` of `W`.  If a chart `U` of an algebraic space `Y` over `W`
is the closed subscheme `W' ×_W V` of `V`, then the inverse image of `T` on `U` is an effective
Cartier divisor. -/
private theorem isSchemeEffectiveCartierPullback_of_definingIdealAt_eq_span
    {Y W : AlgebraicSpaces B S hS} (i : Y ⟶ W) (T W' : ClosedSubspaces B S hS W.1)
    (hW' : definingIdealSheaf B S hS W W' =
      supportedSectionsSubmodule B S hS W.1 W.2
        (Set.range (pointsMap B S hS T.1.toFunctor T.1.ι))
        (SheafOfModules.unit (structureRingSheaf B S hS W)))
    (V : SmallEtale B S hS W.1) (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left))
    (a : Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤))
    (ha : definingIdealAt B S hS W T (op V) = Ideal.span {a})
    (U : SmallEtale B S hS Y.1) (p : U.1.left ⟶ V.1.left)
    (hp : yoneda.map p ≫ V.1.hom = U.1.hom ≫ i.hom)
    (hpc : _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map p))
    (hker : RingHom.ker ((BigFppfOver.toScheme B S hS).map p).appTop.hom =
      definingIdealAt B S hS W W' (op V)) :
    IsSchemeEffectiveCartierPullback B S hS Y (preimageClosedSubspace i T) U.1.left U.1.hom := by
  obtain ⟨hU, hφ⟩ := _root_.AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine
    ((BigFppfOver.toScheme B S hS).map p)
  refine isSchemeEffectiveCartierPullback_of_isRegular_span B S hS Y _ U hU
    (((BigFppfOver.toScheme B S hS).map p).appTop.hom a)
    (isRegular_map_of_ker_eq_torsion _ hφ a fun s ↦ ?_)
    ((definingIdealAt_preimage_eq_map B S hS i T V U p hp).trans ?_)
  · rw [hker]
    exact mem_definingIdealAt_iff_exists_pow_mul_eq_zero B S hS W T W' hW' V hV a ha s
  · rw [ha]
    exact (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)

/-- Let `T` be a locally principal closed subspace of `W`, and `W'` the closed subspace of `W` whose
ideal consists of the functions supported on `T`.  Then the inverse image of `T` on `W'` is an
effective Cartier divisor. -/
theorem isPullbackDefined_ι_of_definingIdealSheaf_eq_supportedSections
    (W : AlgebraicSpaces B S hS) (T W' : ClosedSubspaces B S hS W.1)
    (hT : IsLocallyPrincipal B S hS W T)
    (hW' : definingIdealSheaf B S hS W W' =
      supportedSectionsSubmodule B S hS W.1 W.2
        (Set.range (pointsMap B S hS T.1.toFunctor T.1.ι))
        (SheafOfModules.unit (structureRingSheaf B S hS W))) :
    IsPullbackDefined B S hS
      (ObjectProperty.homMk W'.1.ι :
        (⟨W'.1.toFunctor, W'.2.1⟩ : AlgebraicSpaces B S hS) ⟶ W) T := by
  refine isEffectiveCartierDivisor_of_hasEffectiveCartierEtalePullbacks B S hS _ _
    (hasEffectiveCartierEtalePullbacks_of_pointwise_charts B S hS _ _ fun x ↦ ?_)
  obtain ⟨A₀, g₀, hsurj₀, het₀⟩ := W.2.exists_atlas
  obtain ⟨p, hp⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS W.1 W.2 A₀ g₀).1 hsurj₀
    (pointsMap B S hS W'.1.toFunctor W'.1.ι x)
  obtain ⟨V, m, hVaff, y, hy, a, ha⟩ := exists_affine_chart_definingIdealAt_eq_span B S hS W T hT
    ⟨CostructuredArrow.mk g₀, het₀⟩ ((schemePointsHomeomorph B S hS A₀) p)
  have hyx : chartPointsMap V y = pointsMap B S hS W'.1.toFunctor W'.1.ι x := by
    rw [chartPointsMap_comp B S hS m y, hy]
    change pointsMap B S hS (yoneda.obj A₀) g₀
      ((schemePointsHomeomorph B S hS A₀).symm ((schemePointsHomeomorph B S hS A₀) p)) = _
    rwa [Homeomorph.symm_apply_apply]
  have hsq := W'.2.2.rep.isPullback V.1.hom
  have hR : IsEtale B S hS (W'.2.2.rep.fst V.1.hom) :=
    isEtale_of_isPullback_yoneda B S hS hsq.flip (isEtale_of_presheaf_etale B S hS V.2)
  obtain ⟨v, hv, -⟩ := exists_points_of_isPullback B S hS hsq x
    ((schemePointsHomeomorph B S hS V.1.left).symm y) hyx.symm
  let Y : AlgebraicSpaces B S hS := ⟨W'.1.toFunctor, W'.2.1⟩
  let i : Y ⟶ W := ObjectProperty.homMk W'.1.ι
  let U : SmallEtale B S hS Y.1 :=
    ⟨CostructuredArrow.mk (W'.2.2.rep.fst V.1.hom), presheaf_etale_of_isEtale B S hS hR⟩
  let p : U.1.left ⟶ V.1.left := W'.2.2.rep.snd V.1.hom
  have hpc : _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map p) :=
    W'.2.2.property_snd V.1.hom
  exact ⟨_, _, v, hR, hv, isSchemeEffectiveCartierPullback_of_definingIdealAt_eq_span B S hS i T W'
    hW' V hVaff a ha U p hsq.w.symm hpc (definingIdealAt_eq_ker B S hS W W' V).symm⟩

section StrictTransform

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)
  (Z : ClosedSubspaces B S hS A.1)

/-- Let `b : A' ⟶ A` be the blowup of `A` in `Z`, and `f : X ⟶ A` a morphism.  Then the inverse
image of `f⁻¹(Z)` on the strict transform of `X` is an effective Cartier divisor. -/
theorem isPullbackDefined_strictTransform_of_isBlowupAlong (hb : IsBlowupAlong B S hS Z b) :
    IsPullbackDefined B S hS
      (strictTransformSpaceι B S hS f b (preimageClosedSubspace b Z).1 ≫
        strictTransformPullbackToSource B S hS f b)
      (preimageClosedSubspace f Z) := by
  have hTlp : IsLocallyPrincipal B S hS (strictTransformPullback B S hS f b)
      (exceptionalPreimageClosedSubspace B S hS f b Z) :=
    isLocallyPrincipal_preimage B S hS (strictTransformPullbackToBlowUp B S hS f b)
      (preimageClosedSubspace b Z)
      (isLocallyPrincipal_definingIdealSheaf_of_isEffectiveCartierDivisor B S hS A'
        (preimageClosedSubspace b Z) hb.isPullbackDefined)
  have hmain := isPullbackDefined_ι_of_definingIdealSheaf_eq_supportedSections B S hS
    (strictTransformPullback B S hS f b) (exceptionalPreimageClosedSubspace B S hS f b Z)
    (strictTransform B S hS f b (preimageClosedSubspace b Z).1) hTlp
    (definingIdealSheaf_strictTransform_of_isBlowupAlong B S hS f b Z hb)
  refine isEffectiveCartierDivisor_of_subfunctor_eq ?_ hmain
  change (preimageClosedSubspace f Z).1.preimage
      (strictTransformSpaceι B S hS f b (preimageClosedSubspace b Z).1 ≫
        strictTransformPullbackToSource B S hS f b).hom =
    (exceptionalPreimageClosedSubspace B S hS f b Z).1.preimage
      (strictTransform B S hS f b (preimageClosedSubspace b Z).1).1.ι
  rw [show (strictTransformSpaceι B S hS f b (preimageClosedSubspace b Z).1 ≫
        strictTransformPullbackToSource B S hS f b).hom =
      (strictTransform B S hS f b (preimageClosedSubspace b Z).1).1.ι ≫
        (strictTransformPullbackToSource B S hS f b).hom from rfl,
    preimage_preimageClosedSubspace_comp_toSource B S hS f b Z
      (Y := strictTransformSpace B S hS f b (preimageClosedSubspace b Z).1)
      (strictTransform B S hS f b (preimageClosedSubspace b Z).1).1.ι,
    preimage_exceptionalPreimage_eq_preimage_centre B S hS f b Z
      (Y := strictTransformSpace B S hS f b (preimageClosedSubspace b Z).1)
      (strictTransform B S hS f b (preimageClosedSubspace b Z).1).1.ι]

end StrictTransform

end AlgebraicGeometry.Space

end
