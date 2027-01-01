/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformIsBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierSupportedSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.OpenOffSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformCartierCentre

/-!
# The strict transform is a blowup

Let `b : A' ⟶ A` be the blowup of `A` in `Z`, and `f : X ⟶ A` a morphism.  Then the strict transform
of `X` is the blowup of `X` in `f⁻¹(Z)` (Stacks 0864, part (1)): a morphism `g : Y ⟶ X ×_A A'` for
which `𝒪_Y` has no sections supported over `b⁻¹(Z)` factors through the strict transform.

## Main results

* `AlgebraicGeometry.Space.supportedSectionsSubmodule_unit_le_kernelIdealSheaf`: if `𝒪_Y` has no
  sections supported on `g⁻¹(T)`, then the functions supported on `T` lie in the kernel of `g`.
* `AlgebraicGeometry.Space.exists_comp_eq_strictTransformSpaceι_of_hasNoSectionsSupportedIn`: the
  factorization through the strict transform.
* `AlgebraicGeometry.Space.isBlowupAlong_strictTransform`: the strict transform of `X` is the blowup
  of `X` in the inverse image of the centre ([Stacks, Tag 0864], part (1)).

## References

* [Stacks Project, Tag 0864](https://stacks.math.columbia.edu/tag/0864)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 083S](https://stacks.math.columbia.edu/tag/083S)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology SheafOfModules.Submodule.instCompleteLattice

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `g : Y ⟶ X` be étale with image outside `T`.  Then the functions on `X` supported on `T` lie
in the kernel of `g`. -/
theorem supportedSectionsSubmodule_unit_le_kernelIdealSheaf_of_isEtale
    (X Y : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1))
    (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)
    (hmiss : ∀ v : points B S hS Y.1, pointsMap B S hS Y.1 g.hom v ∉ T)
    (V : (SmallEtale B S hS X.1)ᵒᵖ) :
    (supportedSectionsSubmodule B S hS X.1 X.2 T
        (SheafOfModules.unit (structureRingSheaf B S hS X))).toSubmodule.obj V ≤
      (kernelIdealSheaf B S hS g).obj V := by
  intro s hs
  refine (mem_ker_structureSharp_iff B S hS g V.unop s).2 fun j ↦ ?_
  set W : SmallEtale B S hS Y.1 := j.right.unop with hW
  set h := chartBaseChangeMap B S hS g V.unop j with hh
  have hcomm : W.1.hom ≫ g.hom = yoneda.map h ≫ V.unop.1.hom :=
    (chartDiagramOfIndex B S hS g V.unop j).comm
  set W' : SmallEtale B S hS X.1 := (smallEtalePostcomp B S hS g hg).obj W with hW'
  set m : W' ⟶ V.unop := ObjectProperty.homMk (CostructuredArrow.homMk h hcomm.symm) with hm
  have himage : ImageInOpen B S hS X.1
      (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V.unop))
        V.unop.1.hom ⁻¹' Tᶜ) m := by
    intro v
    exact (congrArg (· ∉ T) (pointsMap_apply_comm B S hS hcomm.symm v)).mpr (hmiss _)
  exact restrict_eq_zero_of_sectionSupportedIn_of_imageInOpen B S hS X T
    (SheafOfModules.unit (structureRingSheaf B S hS X)) V.unop s hs W' m himage

/-- Let `h : W ⟶ V` be a morphism from an étale chart of `Y` to an étale chart of `X` over
`g : Y ⟶ X`, and `T` a closed set of points of `X`.  Then the pullback under `h` of a function on
`V` supported on `T` is supported on `g⁻¹(T)`. -/
private theorem sectionSupportedIn_unit_map {X Y : AlgebraicSpaces B S hS}
    {T : Set (points B S hS X.1)} (hT : IsClosed T) (g : Y ⟶ X) {W : SmallEtale B S hS Y.1}
    {V : SmallEtale B S hS X.1}
    (h : (SmallEtale.toOver B S hS Y.1).obj W ⟶ (SmallEtale.toOver B S hS X.1).obj V)
    (hh : W.1.hom ≫ g.hom = yoneda.map h ≫ V.1.hom)
    (s : (SheafOfModules.unit (structureRingSheaf B S hS X)).val.obj (op V))
    (hs : s ∈ (supportedSectionsSubmodule B S hS X.1 X.2 T
      (SheafOfModules.unit (structureRingSheaf B S hS X))).toSubmodule.obj (op V)) :
    SectionSupportedIn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 g.hom ⁻¹' T)
      (SheafOfModules.unit (structureRingSheaf B S hS Y)) W
      ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map h).op).hom s) := by
  refine sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen B S hS Y _
    (hT.preimage ((pointTopologyFamily B S hS).continuous Y.2 X.2 g.hom)) _ W _ fun U i hi ↦ ?_
  have hU : yoneda.map ((SmallEtale.toOver B S hS Y.1).map i) ≫ W.1.hom = U.1.hom :=
    CostructuredArrow.w i.hom
  have hk : yoneda.map ((SmallEtale.toOver B S hS Y.1).map i ≫ h) ≫ V.1.hom =
      U.1.hom ≫ g.hom := by
    rw [Functor.map_comp, Category.assoc, ← hh, ← Category.assoc, hU]
  obtain ⟨ψ, hψ⟩ := factorsThrough_openOffSubspace B S hS X T hT
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) (U.1.hom ≫ g.hom) (by
      rintro _ ⟨v, rfl⟩
      rw [← hU, pointsMap_comp_apply, pointsMap_comp_apply]
      exact hi v)
  have hzero : (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS Y.1).map i ≫ h)).op).hom s = 0 := RingHom.mem_ker.mp
    (kernelIdealSheaf_le_ker_of_lift B S hS (openOffSubspaceι B S hS X T hT) V _ ψ
      (by rw [hk, ← hψ])
      (supportedSectionsSubmodule_unit_le_kernelIdealSheaf_of_isEtale B S hS X _ T _
        (isEtale_openOffSubspaceι B S hS X T hT)
        (fun v hv ↦ (range_pointsMap_openOffSubspaceι B S hS X T hT).le ⟨v, rfl⟩ hv) (op V) hs))
  rw [Functor.map_comp, op_comp, Functor.map_comp] at hzero
  exact hzero

/-- Let `T` be a closed set of points of `X`, and `g : Y ⟶ X` a morphism such that `𝒪_Y` has no
nonzero section supported on `g⁻¹(T)`.  Then the functions on `X` supported on `T` lie in the kernel
of `g`. -/
theorem supportedSectionsSubmodule_unit_le_kernelIdealSheaf
    (X Y : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) (hT : IsClosed T) (g : Y ⟶ X)
    (hY : HasNoSectionsSupportedIn B S hS Y (pointsMap B S hS Y.1 g.hom ⁻¹' T)
      (SheafOfModules.unit (structureRingSheaf B S hS Y)))
    (V : (SmallEtale B S hS X.1)ᵒᵖ) :
    (supportedSectionsSubmodule B S hS X.1 X.2 T
        (SheafOfModules.unit (structureRingSheaf B S hS X))).toSubmodule.obj V ≤
      (kernelIdealSheaf B S hS g).obj V := fun s hs ↦
  (mem_ker_structureSharp_iff B S hS g V.unop s).2 fun j ↦ RingHom.mem_ker.mpr
    (hY j.right.unop _ (sectionSupportedIn_unit_map B S hS hT g
      (chartBaseChangeMap B S hS g V.unop j) (chartDiagramOfIndex B S hS g V.unop j).comm s hs))

section StrictTransform

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)
  (Z : ClosedSubspaces B S hS A.1)

/-- If the inverse image of `f⁻¹(Z)` under `y : Y ⟶ X` is an effective Cartier divisor, then so is
the inverse image of `Z` under `y ≫ f`. -/
theorem isPullbackDefined_comp_of_isPullbackDefined_preimage {Y : AlgebraicSpaces B S hS}
    (y : Y ⟶ X) (hy : IsPullbackDefined B S hS y (preimageClosedSubspace f Z)) :
    IsPullbackDefined B S hS (y ≫ f) Z := by
  refine isEffectiveCartierDivisor_of_subfunctor_eq
    (D' := preimageClosedSubspace y (preimageClosedSubspace f Z)) ?_ hy
  exact Subfunctor.preimage_comp Z.1 y.hom f.hom

/-- Let `E` be an effective Cartier divisor on `A'`, and `g : Y ⟶ X ×_A A'` a morphism such that
`𝒪_Y` has no nonzero section supported over `E`.  Then `g` factors through the strict transform of
`X`. -/
theorem exists_comp_eq_strictTransformSpaceι_of_hasNoSectionsSupportedIn
    (E : ClosedSubspaces B S hS A'.1) (hE : IsEffectiveCartierDivisor B S hS A' E)
    {Y : AlgebraicSpaces B S hS} (g : Y ⟶ strictTransformPullback B S hS f b)
    (hY : HasNoSectionsSupportedIn B S hS Y
      (pointsMap B S hS Y.1 g.hom ⁻¹' exceptionalPreimageSet B S hS f b E.1)
      (SheafOfModules.unit (structureRingSheaf B S hS Y))) :
    ∃ l : Y ⟶ strictTransformSpace B S hS f b E.1,
      l ≫ strictTransformSpaceι B S hS f b E.1 = g := by
  refine (exists_comp_eq_iff_forall_isAffine_definingIdealAt_le B S hS
    (strictTransformPullback B S hS f b) Y (strictTransform B S hS f b E.1) g).2
    fun U _ a k y hy ↦ le_trans (fun s hs ↦ ?_) (kernelIdealSheaf_le_ker_of_lift B S hS g U k y hy)
  refine supportedSectionsSubmodule_unit_le_kernelIdealSheaf B S hS _ Y _
    (isClosed_exceptionalPreimageSet B S hS f b E.1 E.2) g hY (op U) ?_
  exact (congrArg (fun N : (SheafOfModules.unit
      (structureRingSheaf B S hS (strictTransformPullback B S hS f b))).Submodule ↦
    N.toSubmodule.obj (op U))
      (definingIdealSheaf_strictTransform_of_isEffectiveCartierDivisor B S hS f b E hE)).le hs

/-- Let `b` be the blowup of `A` in `Z`, and `g : Y ⟶ X ×_A A'` a morphism such that the inverse
image of `f⁻¹(Z)` on `Y` is an effective Cartier divisor.  Then `g` factors through the strict
transform of `X`. -/
theorem exists_comp_eq_strictTransformSpaceι (hb : IsBlowupAlong B S hS Z b)
    {Y : AlgebraicSpaces B S hS} (g : Y ⟶ strictTransformPullback B S hS f b)
    (hg : IsPullbackDefined B S hS (g ≫ strictTransformPullbackToSource B S hS f b)
      (preimageClosedSubspace f Z)) :
    ∃ l : Y ⟶ strictTransformSpace B S hS f b (preimageClosedSubspace b Z).1,
      l ≫ strictTransformSpaceι B S hS f b (preimageClosedSubspace b Z).1 = g := by
  have hT : pointsMap B S hS Y.1 g.hom ⁻¹'
        exceptionalPreimageSet B S hS f b (preimageClosedSubspace b Z).1 =
      subspacePointSet B S hS Y.1
        (preimageClosedSubspace (g ≫ strictTransformPullbackToSource B S hS f b)
          (preimageClosedSubspace f Z)).1 := by
    refine (range_pointsMap_preimage_ι B S hS g.hom (exceptionalPreimage B S hS f b
      (preimageClosedSubspace b Z).1)).symm.trans (congrArg (subspacePointSet B S hS Y.1) ?_)
    exact (preimage_exceptionalPreimage_eq_preimage_centre B S hS f b Z g.hom).trans
      (preimage_preimageClosedSubspace_comp_toSource B S hS f b Z g.hom).symm
  refine exists_comp_eq_strictTransformSpaceι_of_hasNoSectionsSupportedIn B S hS f b _
    hb.isPullbackDefined g ?_
  exact (congrArg (fun T ↦ HasNoSectionsSupportedIn B S hS Y T
    (SheafOfModules.unit (structureRingSheaf B S hS Y))) hT).mpr
      (hasNoSectionsSupportedIn_structureSheaf_of_isEffectiveCartierDivisor B S hS Y _ hg)

/-- **Stacks 0864, part (1).**  Let `b : A' ⟶ A` be the blowup of `A` in `Z`, and `f : X ⟶ A` a
morphism.  Then the strict transform of `X` is the blowup of `X` in `f⁻¹(Z)`. -/
@[stacks 0864 "part (1)"]
theorem isBlowupAlong_strictTransform (hb : IsBlowupAlong B S hS Z b) :
    IsBlowupAlong B S hS (preimageClosedSubspace f Z)
      (strictTransformSpaceι B S hS f b (preimageClosedSubspace b Z).1 ≫
        strictTransformPullbackToSource B S hS f b) := by
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS f b
  refine isBlowupAlong_of_existsUnique_lift
    (isPullbackDefined_strictTransform_of_isBlowupAlong B S hS f b Z hb) fun Y y hy ↦ ?_
  obtain ⟨c, hc, hcu⟩ := hb.existsUnique_lift (y ≫ f)
    (isPullbackDefined_comp_of_isPullbackDefined_preimage B S hS f Z y hy)
  have hfst : sq.lift y c hc.symm ≫ strictTransformPullbackToSource B S hS f b = y :=
    sq.lift_fst _ _ _
  obtain ⟨l, hl⟩ := exists_comp_eq_strictTransformSpaceι B S hS f b Z hb
    (sq.lift y c hc.symm) (by rw [hfst]; exact hy)
  refine ⟨l, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans hfst), fun l' hl' ↦ ?_⟩
  have hl' : (l' ≫ strictTransformSpaceι B S hS f b (preimageClosedSubspace b Z).1) ≫
      strictTransformPullbackToSource B S hS f b = y := (Category.assoc _ _ _).trans hl'
  have hcomp : l' ≫ strictTransformSpaceι B S hS f b (preimageClosedSubspace b Z).1 =
      l ≫ strictTransformSpaceι B S hS f b (preimageClosedSubspace b Z).1 := by
    rw [hl]
    refine sq.hom_ext (hl'.trans hfst.symm) ((hcu _ ?_).trans (sq.lift_snd _ _ _).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.w.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hl')))
  exact ObjectProperty.hom_ext _
    ((cancel_mono (strictTransform B S hS f b (preimageClosedSubspace b Z).1).1.ι).1
      (congrArg (fun ψ : Y ⟶ strictTransformPullback B S hS f b ↦ ψ.hom) hcomp))

end StrictTransform

end AlgebraicGeometry.Space

end
