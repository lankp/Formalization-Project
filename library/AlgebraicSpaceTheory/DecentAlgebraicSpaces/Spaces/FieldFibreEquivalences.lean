/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibreEquivalences.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverFieldDecent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange

/-!
# Finite fibers of a decent morphism are discrete

Let `f : X ⟶ Y` be a decent morphism locally of finite type and `X_k` its fiber over a field-valued
point.  If `|X_k|` is finite, then it is discrete.

## Main results

* `AlgebraicGeometry.Space.bijective_pointsMap_of_isIso`,
  `AlgebraicGeometry.Space.discreteTopology_points_of_isIso`: the points under an isomorphism.
* `AlgebraicGeometry.Space.discreteTopology_points_fieldFibre_of_finite_of_isDecent`: the statement
  above (Stacks 0ACK, (4) implies (5)).

## References

* [Stacks Project, Tag 0ACA](https://stacks.math.columbia.edu/tag/0ACA)
* [Stacks Project, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Transfer

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An isomorphism is bijective on points. -/
theorem bijective_pointsMap_of_isIso (α : F ⟶ G) [IsIso α] :
    Function.Bijective (pointsMap B S hS F α) := by
  have h1 : pointsMap B S hS G (inv α) ∘ pointsMap B S hS F α = id := by
    rw [← pointsMap_comp, IsIso.hom_inv_id, pointsMap_id]
  have h2 : pointsMap B S hS F α ∘ pointsMap B S hS G (inv α) = id := by
    rw [← pointsMap_comp, IsIso.inv_hom_id, pointsMap_id]
  exact Function.bijective_iff_has_inverse.mpr ⟨_, congrFun h1, congrFun h2⟩

/-- If `F` and `G` are isomorphic and `|F|` is discrete, then `|G|` is discrete. -/
theorem discreteTopology_points_of_isIso (α : F ⟶ G) [IsIso α]
    (h : DiscreteTopology (points B S hS F)) : DiscreteTopology (points B S hS G) :=
  .of_continuous_injective (continuous_pointsMap B S hS (inv α))
    (bijective_pointsMap_of_isIso B S hS (inv α)).1

end Transfer

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 0ACK**, (4) implies (5) for a decent morphism.  Let `f` be a decent morphism locally of
finite type and `X_k` its fiber over a field-valued point.  If `|X_k|` is finite, then it is
discrete. -/
@[stacks 0ACK "condition (4) implies condition (5) for a decent morphism"]
theorem discreteTopology_points_fieldFibre_of_finite_of_isDecent
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (p : FieldValuedPoint B S hS Y) (hft : IsLocallyOfFiniteType B S hS f)
    (hdecent : IsDecent B S hS f)
    (hfinite : (Set.univ : Set (points B S hS (fieldFibre B S hS f p))).Finite) :
    DiscreteTopology (points B S hS (fieldFibre B S hS f p)) := by
  have hZ : IsAlgebraicSpace B S hS (yoneda.obj p.siteObject) :=
    isAlgebraicSpace_yoneda B S hS p.siteObject
  have hflip : IsAlgebraicSpace B S hS (pullback (fieldMorphism B S hS Y p) f) :=
    isAlgebraicSpace_pullback B S hS (fieldMorphism B S hS Y p) f hZ hX hY
  have hk : Subsingleton ((BigFppfOver.toScheme B S hS).obj p.siteObject) :=
    subsingleton_toScheme_siteObject B S hS Y p
  have hgft : IsLocallyOfFiniteType B S hS (pullback.fst (fieldMorphism B S hS Y p) f) :=
    IsLocallyOfFiniteType.of_isPullback B S hS
      (IsPullback.of_hasPullback (fieldMorphism B S hS Y p) f) hX hY hft
  have hfin : Finite (points B S hS (pullback (fieldMorphism B S hS Y p) f)) := by
    have : Finite (points B S hS (fieldFibre B S hS f p)) := Set.finite_univ_iff.mp hfinite
    exact Finite.of_injective _
      (bijective_pointsMap_of_isIso B S hS
        (pullbackSymmetry (fieldMorphism B S hS Y p) f).hom).1
  exact discreteTopology_points_of_isIso B S hS
    (pullbackSymmetry (fieldMorphism B S hS Y p) f).hom
    (discreteTopology_points_of_finite_of_isDecentSpace B S hS hflip hk
      (pullback.fst (fieldMorphism B S hS Y p) f) hgft (hdecent p.siteObject _) hfin)

end AlgebraicGeometry.Space

end
