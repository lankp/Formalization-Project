/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/IsoOverOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer
public import Preliminaries.SheavesOnSpaces.Stalk.PushforwardLocalIso
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme

/-!
# Stalks of direct images over an open where the morphism is an isomorphism

Let `π : Y ⟶ Z` be an isomorphism over an open `U` of `Z`, and `i : Z ⟶ X` a morphism that is
inducing and surjective on stalks.  For a point `y` over `U` the stalk of `(π ≫ i)_* M` at the image
of `y` has the length of `M_y`.

## Main results

* `isIso_stalkPushforward`, `isIso_stalkMap`: the maps of stalks along `π` are isomorphisms.
* `length_stalk_pushforward_comp`: the length of the stalk.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02O5
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.IsoOverOpen

variable {X Y Z : Scheme.{u}}

/-- Let `π` be an isomorphism over `U` and `y` a point over `U`.  Every neighborhood of `y` contains
the inverse image of a neighborhood of `π(y)`. -/
theorem exists_preimage_le (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)] {y : Y}
    (hy : y ∈ π ⁻¹ᵁ U) (W : Y.Opens) (hyW : y ∈ W) :
    ∃ V : Z.Opens, π.base y ∈ V ∧ π ⁻¹ᵁ V ≤ W := by
  have key : π ⁻¹ᵁ (U.ι ''ᵁ ((π ∣_ U) ''ᵁ ((π ⁻¹ᵁ U).ι ⁻¹ᵁ W))) =
      (π ⁻¹ᵁ U).ι ''ᵁ ((π ⁻¹ᵁ U).ι ⁻¹ᵁ W) := by
    rw [← image_morphismRestrict_preimage π U ((π ∣_ U) ''ᵁ ((π ⁻¹ᵁ U).ι ⁻¹ᵁ W)),
      Scheme.Hom.preimage_image_eq]
  refine ⟨U.ι ''ᵁ ((π ∣_ U) ''ᵁ ((π ⁻¹ᵁ U).ι ⁻¹ᵁ W)), ?_, ?_⟩
  · change y ∈ π ⁻¹ᵁ (U.ι ''ᵁ ((π ∣_ U) ''ᵁ ((π ⁻¹ᵁ U).ι ⁻¹ᵁ W)))
    rw [key]
    exact (Scheme.Opens.mem_ι_image_iff (x := (⟨y, hy⟩ : π ⁻¹ᵁ U))).mpr hyW
  · rw [key]
    exact Scheme.Hom.image_preimage_le _ W

/-- If `π` is an isomorphism over `U`, then every point of `U` is the image of a point. -/
theorem exists_mem_preimage (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)] {z : Z} (hz : z ∈ U) :
    ∃ y : Y, y ∈ π ⁻¹ᵁ U ∧ π.base y = z := by
  obtain ⟨⟨y, hy⟩, hyz⟩ := (Scheme.Hom.homeomorph (π ∣_ U)).surjective ⟨z, hz⟩
  refine ⟨y, hy, ?_⟩
  rw [← morphismRestrict_base_coe π U ⟨y, hy⟩]
  exact congrArg Subtype.val hyz

/-- If `π` is an isomorphism over `U` and `y` lies over `U`, then `(π_* M)_{π(y)} ⟶ M_y` is an
isomorphism. -/
theorem isIso_stalkPushforward (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)] (M : Y.Modules)
    {y : Y} (hy : y ∈ π ⁻¹ᵁ U) :
    IsIso (TopCat.Presheaf.stalkPushforward Ab.{u} π.base M.val.presheaf y) :=
  TopCat.Presheaf.isIso_stalkPushforward_of_exists_preimage_le _ _ _
    fun W hW ↦ exists_preimage_le π U hy W hW

/-- If `π` is an isomorphism over `U` and `y` lies over `U`, then the map of local rings at `y` is
an isomorphism. -/
theorem isIso_stalkMap (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)] {y : Y}
    (hy : y ∈ π ⁻¹ᵁ U) : IsIso (π.stalkMap y) := by
  rw [← Arrow.isIso_iff_isIso_of_isIso
    (morphismRestrictStalkMap π U (⟨y, hy⟩ : π ⁻¹ᵁ U)).hom]
  exact ((AlgebraicGeometry.isIso_iff_isIso_stalkMap (π ∣_ U)).mp inferInstance).2 ⟨y, hy⟩

/-- If `π` is an isomorphism over `U`, `y` lies over `U`, and `i` is surjective on stalks, then the
map of local rings of `π ≫ i` at `y` is surjective. -/
theorem surjective_stalkMap_comp (i : Z ⟶ X) [SurjectiveOnStalks i] (π : Y ⟶ Z) (U : Z.Opens)
    [IsIso (π ∣_ U)] {y : Y} (hy : y ∈ π ⁻¹ᵁ U) :
    Function.Surjective ((π ≫ i).stalkMap y) := by
  have hπ : IsIso (π.stalkMap y) := isIso_stalkMap π U hy
  have h2 : Function.Surjective (π.stalkMap y) := (ConcreteCategory.bijective_of_isIso _).2
  have h1 : Function.Surjective (i.stalkMap (π.base y)) := i.stalkMap_surjective _
  simp only [Scheme.Hom.stalkMap_comp]
  exact h2.comp h1

/-- If `π` is an isomorphism over `U`, `y` lies over `U`, and `i` is inducing, then the map from the
stalk of `(π ≫ i)_* M` to `M_y` is bijective. -/
theorem bijective_stalkPushforwardComparison_comp (i : Z ⟶ X)
    (hi : Topology.IsInducing (ConcreteCategory.hom i.base)) (π : Y ⟶ Z) (U : Z.Opens)
    [IsIso (π ∣_ U)] (M : Y.Modules) {y : Y} (hy : y ∈ π ⁻¹ᵁ U) :
    Function.Bijective (DCAG.Chow.stalkPushforwardComparison (π ≫ i) M y) := by
  have hiiso : IsIso (TopCat.Presheaf.stalkPushforward Ab.{u} i.base
      (π.base _* M.val.presheaf) (π.base y)) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab.{u} hi _ _
  have hπiso := isIso_stalkPushforward π U M hy
  have hcomp : TopCat.Presheaf.stalkPushforward Ab.{u} (π ≫ i).base M.val.presheaf y =
      TopCat.Presheaf.stalkPushforward Ab.{u} i.base (π.base _* M.val.presheaf) (π.base y) ≫
        TopCat.Presheaf.stalkPushforward Ab.{u} π.base M.val.presheaf y :=
    TopCat.Presheaf.stalkPushforward.comp Ab.{u} M.val.presheaf π.base i.base y
  have : IsIso (TopCat.Presheaf.stalkPushforward Ab.{u} (π ≫ i).base M.val.presheaf y) := by
    rw [hcomp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiiso hπiso
  exact ConcreteCategory.bijective_of_isIso
    (TopCat.Presheaf.stalkPushforward Ab.{u} (π ≫ i).base M.val.presheaf y)

/-- Let `π` be an isomorphism over `U`, `y` a point over `U`, and `i` inducing and surjective on
stalks.  Then the stalk of `(π ≫ i)_* M` at the image of `y` has the length of `M_y`. -/
theorem length_stalk_pushforward_comp (i : Z ⟶ X)
    (hi : Topology.IsInducing (ConcreteCategory.hom i.base)) [SurjectiveOnStalks i]
    (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)] (M : Y.Modules) {y : Y} (hy : y ∈ π ⁻¹ᵁ U) :
    Module.length (X.presheaf.stalk ((π ≫ i).base y))
        (((Scheme.Modules.pushforward (π ≫ i)).obj M).presheaf.stalk ((π ≫ i).base y)) =
      Module.length (Y.presheaf.stalk y) (M.presheaf.stalk y) := by
  have hbij := bijective_stalkPushforwardComparison_comp i hi π U M hy
  let c : (((Scheme.Modules.pushforward (π ≫ i)).obj M).presheaf.stalk ((π ≫ i).base y)) ≃+
      M.presheaf.stalk y :=
    AddEquiv.ofBijective
      (AddMonoidHom.mk' (DCAG.Chow.stalkPushforwardComparison (π ≫ i) M y)
        (DCAG.Chow.stalkPushforwardComparison_add (π ≫ i) M y)) hbij
  refine Module.length_eq_of_surjective_of_addEquiv ((π ≫ i).stalkMap y).hom
    (surjective_stalkMap_comp i π U hy) c.symm fun r n ↦ ?_
  have hsmul := DCAG.Chow.stalkPushforwardComparison_smul (π ≫ i) M y r (c.symm n)
  have hc : c (r • c.symm n) = ((π ≫ i).stalkMap y) r • n := by
    rw [show c (r • c.symm n) = DCAG.Chow.stalkPushforwardComparison (π ≫ i) M y
        (r • c.symm n) from rfl, hsmul,
      show DCAG.Chow.stalkPushforwardComparison (π ≫ i) M y (c.symm n) = c (c.symm n) from rfl,
      c.apply_symm_apply]
  rw [← hc, c.symm_apply_apply]

end DCAG.AlgebraicGeometry.IsoOverOpen
