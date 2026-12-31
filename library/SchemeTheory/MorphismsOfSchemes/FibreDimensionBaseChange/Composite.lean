/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreDimensionBaseChange/Composite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Morphisms.FlatMorphisms.FlatLocusBaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PointwiseBaseChange
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.FibreDimension
public import SchemeTheory.MoreOnMorphisms.Morphisms.Flat.FibrewiseFiber

/-!
# Dimension of the fibres of a composition

Let `f : X ⟶ Y` and `g : Y ⟶ S` be locally of finite type, `x` a point of `X`, `y = f x` and `s = g
y`. Then `dim_x X_s ≤ dim_x X_y + dim_y Y_s`, with equality if `X_s ⟶ Y_s` is flat at `x`.

## Main definitions


## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_fiber_comp_le_add`: the inequality.
* `AlgebraicGeometry.topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt_fiberHom`,
  `AlgebraicGeometry.topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt`: equality if `X_s ⟶ Y_s`
  is flat at `x`, and if `f` is.

## References

* [Stacks Project, Tag 02JS](https://stacks.math.columbia.edu/tag/02JS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace DCAG.Flatness

universe u

namespace AlgebraicGeometry

variable {X Y S : Scheme.{u}}

/-! ### The morphism of fibres induced by the first factor of a composition -/

/-- The morphism of fibres sends the point of the fibre given by `x` to the one given by `f x`. -/
lemma fiberHom_asFiber (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    fiberHom f g ((f ≫ g) x) ((f ≫ g).asFiber x) = g.asFiber (f x) := by
  apply (g.fiberι _).isEmbedding.injective
  rw [← Scheme.Hom.comp_apply, fiberHom_fiberι]
  change f ((f ≫ g).fiberι _ ((f ≫ g).asFiber x)) = g.fiberι _ (g.asFiber (f x))
  rw [Scheme.Hom.fiberι_asFiber, Scheme.Hom.fiberι_asFiber]

/-- If `f` is locally of finite type, so is the morphism of fibres. -/
instance locallyOfFiniteType_fiberHom (f : X ⟶ Y) (g : Y ⟶ S) [LocallyOfFiniteType f]
    (s : S) : LocallyOfFiniteType (fiberHom f g s) :=
  MorphismProperty.of_isPullback (isPullback_fiberHom f g s).flip inferInstance

/-! ### The dimension of the fibre of a composition -/

/-- **Stacks 02JS, the inequality.** For `f` and `g` locally of finite type, `dim_x X_s ≤ dim_x X_y
+ dim_y Y_s`. -/
@[stacks 02JS "the inequality"]
theorem topologicalKrullDimAt_fiber_comp_le_add (f : X ⟶ Y) (g : Y ⟶ S)
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] (x : X) :
    topologicalKrullDimAt ((f ≫ g).fiber ((f ≫ g) x)) ((f ≫ g).asFiber x) ≤
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) +
        topologicalKrullDimAt (g.fiber (g (f x))) (g.asFiber (f x)) := by
  have hdim := topologicalKrullDimAt_le_fiber_add_topologicalKrullDimAt_target
    (S.residueField ((f ≫ g) x))
    ((f ≫ g).fiberToSpecResidueField ((f ≫ g) x)) (g.fiberToSpecResidueField ((f ≫ g) x))
    (fiberHom f g ((f ≫ g) x)) (fiberHom_fiberToSpecResidueField f g _)
    ((f ≫ g).asFiber x)
  have hfib :=
    topologicalKrullDimAt_fiber_eq_of_isPullback
      (isPullback_fiberHom f g ((f ≫ g) x)).flip ((f ≫ g).asFiber x)
  rw [Scheme.Hom.fiberι_asFiber (f ≫ g) x] at hfib
  rwa [hfib, fiberHom_asFiber f g x] at hdim

/-! ### Additivity of the residue-field transcendence degrees -/

/-- The transcendence degrees of the residue field extensions of `f` and `g` add up to the one of
their composite. -/
private lemma trdeg_residueField_comp (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    letI := (g.residueFieldMap (f x)).hom.toAlgebra
    letI := (f.residueFieldMap x).hom.toAlgebra
    letI := ((f.residueFieldMap x).hom.comp (g.residueFieldMap (f x)).hom).toAlgebra
    Algebra.trdeg (S.residueField (g (f x))) (Y.residueField (f x)) +
        Algebra.trdeg (Y.residueField (f x)) (X.residueField x) =
      Algebra.trdeg (S.residueField (g (f x))) (X.residueField x) := by
  let := (g.residueFieldMap (f x)).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let := ((f.residueFieldMap x).hom.comp (g.residueFieldMap (f x)).hom).toAlgebra
  have : IsScalarTower (S.residueField (g (f x))) (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact _root_.trdeg_add_eq _ _

/-- The residue field extension of `f ≫ g` and the composite of the extensions of `f` and `g` have
the same transcendence degree. -/
private lemma trdeg_residueField_comp_congr (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    letI := ((f ≫ g).residueFieldMap x).hom.toAlgebra
    letI := ((f.residueFieldMap x).hom.comp (g.residueFieldMap (f x)).hom).toAlgebra
    Algebra.trdeg (S.residueField ((f ≫ g) x)) (X.residueField x) =
      Algebra.trdeg (S.residueField (g (f x))) (X.residueField x) := by
  have hmap : ((f ≫ g).residueFieldMap x).hom =
      ((f.residueFieldMap x).hom).comp ((g.residueFieldMap (f x)).hom) :=
    congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x)
  exact congrArg (fun k : S.residueField (g (f x)) →+* X.residueField x =>
    letI := k.toAlgebra; Algebra.trdeg (S.residueField (g (f x))) (X.residueField x)) hmap

/-- The transcendence degrees of the residue field extensions of `f` and `g` add up to the one of `f
≫ g`, in `WithBot ℕ∞`. -/
private lemma trdeg_residueField_comp_toENat (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    letI := (g.residueFieldMap (f x)).hom.toAlgebra
    letI := (f.residueFieldMap x).hom.toAlgebra
    letI := ((f ≫ g).residueFieldMap x).hom.toAlgebra
    (Cardinal.toENat (Algebra.trdeg (S.residueField (g (f x))) (Y.residueField (f x))) :
          WithBot ℕ∞) +
        (Cardinal.toENat (Algebra.trdeg (Y.residueField (f x)) (X.residueField x)) :
          WithBot ℕ∞) =
      (Cardinal.toENat (Algebra.trdeg (S.residueField ((f ≫ g) x)) (X.residueField x)) :
        WithBot ℕ∞) := by
  let := (g.residueFieldMap (f x)).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let := ((f ≫ g).residueFieldMap x).hom.toAlgebra
  let := ((f.residueFieldMap x).hom.comp (g.residueFieldMap (f x)).hom).toAlgebra
  rw [trdeg_residueField_comp_congr f g x]
  simpa only [map_add, WithBot.coe_add] using
    congrArg (fun c : Cardinal => (Cardinal.toENat c : WithBot ℕ∞))
      (trdeg_residueField_comp f g x)

/-! ### Equality under flatness -/

/-- The local ring at `x` of the fibre of `f` has dimension at most that of the local ring at `x` of
the fibre of `X_s ⟶ Y_s`. -/
private lemma ringKrullDim_stalk_fiber_le_closedFibre (f : X ⟶ Y) (g : Y ⟶ S)
    [LocallyOfFiniteType f] (x : X) :
    ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) ≤
      ringKrullDim (((fiberHom f g ((f ≫ g) x)).fiber
        (fiberHom f g ((f ≫ g) x) ((f ≫ g).asFiber x))).presheaf.stalk
          ((fiberHom f g ((f ≫ g) x)).asFiber ((f ≫ g).asFiber x))) := by
  have hsq : IsPullback ((f ≫ g).fiberι ((f ≫ g) x)) (fiberHom f g ((f ≫ g) x)) f
      (g.fiberι ((f ≫ g) x)) := (isPullback_fiberHom f g ((f ≫ g) x)).flip
  have hbase : f x = (g.fiberι ((f ≫ g) x))
      (fiberHom f g ((f ≫ g) x) ((f ≫ g).asFiber x)) := by
    rw [fiberHom_asFiber f g x]
    exact (Scheme.Hom.fiberι_asFiber g (f x)).symm
  have hpoint :
      fiberMap (fiberHom f g ((f ≫ g) x)) ((f ≫ g).fiberι ((f ≫ g) x))
          (g.fiberι ((f ≫ g) x)) f hsq.w
          (fiberHom f g ((f ≫ g) x) ((f ≫ g).asFiber x))
          ((fiberHom f g ((f ≫ g) x)).asFiber ((f ≫ g).asFiber x)) =
        (f.fiberHomeo ((g.fiberι ((f ≫ g) x))
          (fiberHom f g ((f ≫ g) x) ((f ≫ g).asFiber x)))).symm ⟨x, hbase⟩ := by
    apply (f.fiberι _).isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, fiberMap_fiberι]
    simp only [Scheme.Hom.comp_apply, Scheme.Hom.fiberι_fiberHomeo_symm,
      Scheme.Hom.fiberι_asFiber]
  have hle := ringKrullDim_stalk_fiber_le_of_baseChange hsq ((f ≫ g).asFiber x)
  rwa [hpoint, ringKrullDim_stalk_fiberHomeo_symm f x _ hbase] at hle

/-- **Stacks 02JS, equality.** For `f` and `g` locally of finite type, `dim_x X_s = dim_x X_y +
dim_y Y_s` if `X_s ⟶ Y_s` is flat at `x`. -/
@[stacks 02JS "equality for a flat morphism of fibres"]
theorem topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt_fiberHom (f : X ⟶ Y)
    (g : Y ⟶ S) [LocallyOfFiniteType f] [LocallyOfFiniteType g] (x : X)
    (hflat : IsFlatAt (fiberHom f g ((f ≫ g) x)).toLRSHom.toShHom
      ((f ≫ g).asFiber x)) :
    topologicalKrullDimAt ((f ≫ g).fiber ((f ≫ g) x)) ((f ≫ g).asFiber x) =
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) +
        topologicalKrullDimAt (g.fiber (g (f x))) (g.asFiber (f x)) := by
  refine le_antisymm (topologicalKrullDimAt_fiber_comp_le_add f g x) ?_
  let := (g.residueFieldMap (f x)).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let := ((f ≫ g).residueFieldMap x).hom.toAlgebra
  have : IsLocallyNoetherian ((f ≫ g).fiber ((f ≫ g) x)) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType (f ≫ g) ((f ≫ g) x)
  have : IsLocallyNoetherian (g.fiber ((f ≫ g) x)) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType g ((f ≫ g) x)
  have hsum := ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat_stalkMap
    (fiberHom f g ((f ≫ g) x)) ((f ≫ g).asFiber x) hflat
  have hA : ringKrullDim ((g.fiber ((f ≫ g) x)).presheaf.stalk
        (fiberHom f g ((f ≫ g) x) ((f ≫ g).asFiber x))) =
      ringKrullDim ((g.fiber (g (f x))).presheaf.stalk (g.asFiber (f x))) :=
    congrArg (fun p : g.fiber (g (f x)) => ringKrullDim ((g.fiber (g (f x))).presheaf.stalk p))
      (fiberHom_asFiber f g x)
  rw [hA] at hsum
  rw [topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg f x,
    topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg g (f x),
    topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg (f ≫ g) x, hsum,
    ← trdeg_residueField_comp_toENat f g x]
  exact (add_le_add (add_le_add (ringKrullDim_stalk_fiber_le_closedFibre f g x) le_rfl)
    le_rfl).trans_eq (by ac_rfl)

/-- **Stacks 02JS, equality.** For `f` and `g` locally of finite type, `dim_x X_s = dim_x X_y +
dim_y Y_s` if `f` is flat at `x`. -/
@[stacks 02JS "equality when the first morphism is flat"]
theorem topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt (f : X ⟶ Y) (g : Y ⟶ S)
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] (x : X)
    (hflat : IsFlatAt f.toLRSHom.toShHom x) :
    topologicalKrullDimAt ((f ≫ g).fiber ((f ≫ g) x)) ((f ≫ g).asFiber x) =
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) +
        topologicalKrullDimAt (g.fiber (g (f x))) (g.asFiber (f x)) := by
  refine topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt_fiberHom f g x ?_
  refine isFlatAt_of_isPullback (isPullback_fiberHom f g ((f ≫ g) x))
    ((f ≫ g).asFiber x) ?_
  rw [Scheme.Hom.fiberι_asFiber (f ≫ g) x]
  exact hflat

end AlgebraicGeometry

end
