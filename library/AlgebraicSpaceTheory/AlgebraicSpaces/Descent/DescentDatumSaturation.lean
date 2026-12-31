/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumSaturation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.OpenImmersionEtaleDescent

/-!
# The range of a descent datum descends

Let `f : X ⟶ Y` be a morphism of presheaves on the big fppf site of `S`, `h : h_a ⟶ Y`, and
`q : c ⟶ a` a surjective étale morphism of the site.  If the base change `r : A ⟶ h_c` of `f` is an
immersion, then its image in `c` is the preimage of a locally closed subset of `a`.

## Main results

* `IsOpenMap.isLocallyClosed_image_of_preimage_image_eq`: the image of a saturated locally closed
  set under an open continuous surjection is locally closed.
* `AlgebraicGeometry.Space.preimage_image_range_eq_range`: the image of `r` is saturated for `q`.
* `AlgebraicGeometry.Space.exists_isLocallyClosed_preimage_eq_range_of_isImmersion`

## References

* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- The image of a saturated locally closed set under an open continuous surjection is locally
closed. -/
theorem IsOpenMap.isLocallyClosed_image_of_preimage_image_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {φ : X → Y} (hopen : IsOpenMap φ) (hcont : Continuous φ)
    (hsurj : Function.Surjective φ) {T : Set X} (hsat : φ ⁻¹' (φ '' T) = T)
    (hT : IsLocallyClosed T) : IsLocallyClosed (φ '' T) := by
  rw [isLocallyClosed_iff_isOpen_coborder,
    ← (hopen.isQuotientMap hcont hsurj).isCoinducing.isOpen_preimage,
    ← coborder_preimage hopen hcont, hsat]
  exact hT.isOpen_coborder

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace Space

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj c}

/-- Let `r : A ⟶ h_c` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`.  If `r` is
representable and `q : c ⟶ a` is surjective, then the image of `r` in `c` is the preimage of its
image in `a`. -/
theorem preimage_image_range_eq_range (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q)) :
    ((BigFppfOver.toScheme B S hS).map q).base ⁻¹'
        (((BigFppfOver.toScheme B S hS).map q).base ''
          Set.range ((BigFppfOver.toScheme B S hS).map
            (hrep.snd (𝟙 (yoneda.obj c)))).base) =
      Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (𝟙 (yoneda.obj c)))).base := by
  have sqD : IsPullback ((BigFppfOver.toScheme B S hS).map (pullback.fst q q))
      ((BigFppfOver.toScheme B S hS).map (pullback.snd q q))
      ((BigFppfOver.toScheme B S hS).map q) ((BigFppfOver.toScheme B S hS).map q) :=
    (IsPullback.of_hasPullback q q).map (BigFppfOver.toScheme B S hS)
  have hsnd : Surjective ((BigFppfOver.toScheme B S hS).map (pullback.snd q q)) :=
    MorphismProperty.of_isPullback sqD hqs
  rw [← Scheme.image_preimage_eq_of_isPullback sqD,
    preimage_range_eq_preimage_range sq hrep, Set.image_preimage_eq _ hsnd.surj]

/-- Let `r : A ⟶ h_c` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, for a surjective
étale morphism `q : c ⟶ a`.  If `r` is an immersion, then its image in `c` is the preimage of a
locally closed subset of `a`. -/
theorem exists_isLocallyClosed_preimage_eq_range_of_isImmersion
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q))
    (hr : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r) :
    ∃ V : Set ((BigFppfOver.toScheme B S hS).obj a), IsLocallyClosed V ∧
      ((BigFppfOver.toScheme B S hS).map q).base ⁻¹' V =
        Set.range ((BigFppfOver.toScheme B S hS).map
          (hr.rep.snd (𝟙 (yoneda.obj c)))).base := by
  have himm : _root_.AlgebraicGeometry.IsImmersion
      ((BigFppfOver.toScheme B S hS).map (hr.rep.snd (𝟙 (yoneda.obj c)))) :=
    hr.property_snd (𝟙 (yoneda.obj c))
  have := hqe
  have hsat := preimage_image_range_eq_range sq hr.rep hqs
  refine ⟨_, ?_, hsat⟩
  exact ((BigFppfOver.toScheme B S hS).map q).isOpenMap.isLocallyClosed_image_of_preimage_image_eq
    ((BigFppfOver.toScheme B S hS).map q).continuous hqs.surj hsat
    (((BigFppfOver.toScheme B S hS).map
      (hr.rep.snd (𝟙 (yoneda.obj c)))).isLocallyClosed_range)

end Space

end AlgebraicGeometry
