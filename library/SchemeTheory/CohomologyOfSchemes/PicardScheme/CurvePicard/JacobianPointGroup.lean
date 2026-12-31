/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/JacobianPointGroup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteOpenFactorizationExistence
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Discriminant.DualizingModuleCompleteIntersection
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CommutativeAlgebra.Different.Formula.SquarePresentation
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.AugmentedEtale
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.StrictTensorProduct
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.MoreOnAlgebra.Properties.PrincipalOpens.GeometricBranches
public import Preliminaries.MoreOnAlgebra.TorComparison.Determinant
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ConstructionsOfSchemes.PicardScheme.CurvePicard.JacobianPoints
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import SchemeTheory.DiscriminantsAndDifferents.DualizingComposition.Factorizations
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleFinite
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.FlatOverBase
public import SchemeTheory.DiscriminantsAndDifferents.OpenImmersionOfAway
public import SchemeTheory.DiscriminantsAndDifferents.SelfFactorization
public import SchemeTheory.DiscriminantsAndDifferents.SyntomicFibres
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MorphismsOfSchemes.Etale.FlatUnramified
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsRank
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberCriterion
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.Varieties.LiftInvertible.Surjective

/-!
# The rational points of the Jacobian

Let `X` be a smooth projective curve over a field `k` with a rational point and a representable
Picard functor, and `J = Pic⁰_{X/k}` its Jacobian.  The group `J(k)` is the group `Pic⁰(X)` of line
bundles of degree zero.

## Main definitions

* `DCAG.PicardFunctor.jacobianPointsAddEquiv`: the isomorphism `J(k) ≅ Pic⁰(X)`.

## Main results

* `DCAG.PicardCurve.picardDegree_schemePullbackClass_of_isPullback`: an extension of the field does
  not change the degree of a line bundle on a proper curve.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02KH
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

/-! ### The degree and extensions of the field -/

namespace DCAG.PicardCurve

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k'] {Z Z' : Scheme.{u}}
  {g' : Z' ⟶ Z} {f' : Z' ⟶ Spec (.of k')} {fZ : Z ⟶ Spec (.of k)}

/-- An extension of the field does not change the Euler characteristic of a line bundle. -/
theorem classEuler_schemePullbackClass_of_isPullback
    (h : IsPullback g' f' fZ (Spec.map (CommRingCat.ofHom (algebraMap k k')))) [IsProper fZ]
    (y : DCAG.Picard.ofScheme Z) :
    classEuler f' (DCAG.Picard.schemePullbackClass g' y) = classEuler fZ y := by
  obtain ⟨e⟩ := nonempty_rep_schemePullbackClass_iso g' y
  simp only [classEuler, finrank_cohomologyOverField_eq_of_iso k' f' e,
    finrank_cohomologyOverField_baseChange_field k k' g' f' fZ h]

/-- The degree of a line bundle is the difference of its Euler characteristic and that of the
structure sheaf. -/
private theorem classEuler_sub_zero_eq_picardDegree {K : Type u} [Field K] {Z : Scheme.{u}}
    (fZ : Z ⟶ Spec (.of K)) [IsProper fZ] [IsCurve K fZ] (hdim : topologicalKrullDim Z ≤ 1)
    (y : DCAG.Picard.ofScheme Z) :
    classEuler fZ y - classEuler fZ 0 =
      picardDegree K fZ hdim (DCAG.GluePicard.picardModelAddEquiv Z.toRingedSpace y) := by
  have h1 := classEuler_sub_eq_picardDegree fZ hdim y
  have h2 := classEuler_sub_eq_picardDegree fZ hdim 0
  rw [map_zero, map_zero] at h2
  lia

/-- An extension of the field does not change the degree of a line bundle on a proper curve. -/
theorem picardDegree_schemePullbackClass_of_isPullback
    (h : IsPullback g' f' fZ (Spec.map (CommRingCat.ofHom (algebraMap k k'))))
    [IsProper fZ] [IsCurve k fZ] [IsProper f'] [IsCurve k' f']
    (hdim : topologicalKrullDim Z ≤ 1) (hdim' : topologicalKrullDim Z' ≤ 1)
    (y : DCAG.Picard.ofScheme Z) :
    picardDegree k' f' hdim' (DCAG.GluePicard.picardModelAddEquiv Z'.toRingedSpace
        (DCAG.Picard.schemePullbackClass g' y)) =
      picardDegree k fZ hdim (DCAG.GluePicard.picardModelAddEquiv Z.toRingedSpace y) := by
  have h1 := classEuler_sub_zero_eq_picardDegree f' hdim' (DCAG.Picard.schemePullbackClass g' y)
  have h3 := classEuler_sub_zero_eq_picardDegree fZ hdim y
  have e1 := classEuler_schemePullbackClass_of_isPullback h y
  have e0 := classEuler_schemePullbackClass_of_isPullback h (0 : DCAG.Picard.ofScheme Z)
  rw [DCAG.PicardFunctor.schemePullbackClass_zero] at e0
  lia

end DCAG.PicardCurve

/-! ### Points of group schemes over a field -/

namespace DCAG.Groupoids

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  (A : Over (Spec (.of k))) [GrpObj A]

/-- The structure morphism `Spec K ⟶ Spec k`, as a morphism to the unit object of the schemes over
`k`. -/
def fieldStructureHom :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ 𝟙_ (Over (Spec (.of k))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k K))) (Category.comp_id _)

/-- The morphism `Spec k ⟶ Spec k` of the identity is the identity. -/
theorem specMap_algebraMap_self :
    Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
  rw [Algebra.algebraMap_self]
  exact Spec.map_id _

/-- The rational points of a group scheme over `k` are the morphisms from `Spec k` over `k`, as
groups. -/
def selfFieldPointsMulEquiv :
    (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃*
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ A) :=
  MulEquiv.mk'
    { toFun := fun p ↦ fieldStructureHom k ≫ p
      invFun := fun z ↦ Over.homMk (U := 𝟙_ (Over (Spec (.of k))))
        (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) (𝟙 (Spec (.of k)))
        (by simp) ≫ z
      left_inv := fun p ↦ by
        ext
        simp [fieldStructureHom]
      right_inv := fun z ↦ by
        ext
        simp [fieldStructureHom] }
    (fun p p' ↦ MonObj.comp_mul (fieldStructureHom k) p p')

end DCAG.Groupoids

namespace DCAG.PicardCurve

variable {k k' : Type u} [Field k] [Field k'] {Z Z' : Scheme.{u}}
  {f' : Z' ⟶ Spec (.of k')} {fZ : Z ⟶ Spec (.of k)} [IsProper fZ] [IsProper f']
  [IsCurve k fZ] [IsCurve k' f']
  {hdim : topologicalKrullDim Z ≤ 1} {hdim' : topologicalKrullDim Z' ≤ 1}

/-- An isomorphism of Picard groups that preserves the degrees restricts to the subgroups of degree
zero. -/
def picardDegreeZeroAddEquivOfDegree (e : schemePicard Z ≃+ schemePicard Z')
    (he : ∀ x, picardDegree k' f' hdim' (e x) = picardDegree k fZ hdim x) :
    picardDegreeZero k fZ hdim ≃+ picardDegreeZero k' f' hdim' where
  toFun x := ⟨e x, (mem_picardDegreeZero_iff _ _ _ _).2
    ((he x).trans ((mem_picardDegreeZero_iff _ _ _ _).1 x.2))⟩
  invFun y := ⟨e.symm y, (mem_picardDegreeZero_iff _ _ _ _).2 (by
    rw [← he, e.apply_symm_apply]
    exact (mem_picardDegreeZero_iff _ _ _ _).1 y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

end DCAG.PicardCurve

/-! ### The Jacobian -/

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]
  (K : Type u) [Field K] [Algebra k K] (hK : B.Contains (Spec (.of K)))

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts in
/-- The morphisms from a scheme `T` to `Pic⁰_{X/k}` are the points of degree zero of the Picard
functor over `T`, as groups. -/
def degreeZeroHomAddEquiv (T : BigFppfOver B (Spec (.of k)) hk) :
    letI := jacobianGrpObj B hX hk f σ hσ
    Additive (T ⟶ picardSchemeDegreeComponent B hX hk f σ hσ 0) ≃+
      degreeZeroAddSubgroup B hX hk f σ hσ T :=
  letI := jacobianGrpObj B hX hk f σ hσ
  AddEquiv.mk' (Additive.toMul.trans ((degreeZeroGrpRepresentableBy B hX hk f σ hσ).homEquiv'.trans
      (Multiplicative.toAdd : Multiplicative (degreeZeroAddSubgroup B hX hk f σ hσ T) ≃ _)))
    (fun ψ ψ' ↦ by
      change Multiplicative.toAdd ((degreeZeroGrpRepresentableBy B hX hk f σ hσ).homEquiv'
        (CartesianMonoidalCategory.lift ψ.toMul ψ'.toMul ≫
          (degreeZeroGrpRepresentableBy B hX hk f σ hσ).homEquiv'.symm
            ((degreeZeroGrpRepresentableBy B hX hk f σ hσ).homEquiv'
                (CartesianMonoidalCategory.fst _ _) *
              (degreeZeroGrpRepresentableBy B hX hk f σ hσ).homEquiv'
                (CartesianMonoidalCategory.snd _ _)))) = _
      rw [Functor.RepresentableBy.homEquiv'_comp, Equiv.apply_symm_apply, map_mul,
        ← Functor.RepresentableBy.homEquiv'_comp, ← Functor.RepresentableBy.homEquiv'_comp,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
      rfl)

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts in
/-- The morphisms from a scheme `T` to the Jacobian are the points of degree zero of the Picard
functor over `T`, as groups. -/
def jacobianHomAddEquiv (T : BigFppfOver B (Spec (.of k)) hk) :
    Additive ((Over.post (X := B.obj hk) B.inclusion).obj T ⟶ (jacobianGrp B hX hk f σ hσ).X) ≃+
      degreeZeroAddSubgroup B hX hk f σ hσ T :=
  haveI := preservesFiniteProducts_overPost_bigFppfInclusion B (Spec (.of k)) hk
  letI := jacobianGrpObj B hX hk f σ hσ
  ((fullyFaithfulOverPostBigFppfInclusion B (Spec (.of k)) hk).homMulEquiv
    (X := T) (M := picardSchemeDegreeComponent B hX hk f σ hσ 0)).symm.toAdditive.trans
    (degreeZeroHomAddEquiv B hX hk f σ hσ T)

/-- The isomorphism `J(k) ≅ Pic⁰(X_k)` for `X_k = X ×_k Spec k`. -/
def jacobianPointsAddEquivFieldSelf :
    Additive (𝟙_ (Over (Spec (.of k))) ⟶ (jacobianGrp B hX hk f σ hσ).X) ≃+
      picardDegreeZero k (fieldCurve B hX hk f k hk)
        (topologicalKrullDim_fieldCurve_le B hX hk f k hk) :=
  (DCAG.Groupoids.selfFieldPointsMulEquiv (jacobianGrp B hX hk f σ hσ).X).toAdditive.trans
    ((jacobianHomAddEquiv B hX hk f σ hσ (fieldObj B hk k hk)).trans
      (degreeZeroFieldAddEquiv B hX hk f σ hσ k hk))

/-- The projection `X ×_k Spec k ⟶ X` is an isomorphism. -/
instance isIso_fieldSelfFst :
    IsIso (pullback.fst (B.inclusion.map f) (B.inclusion.map (fieldObj B hk k hk).hom)) := by
  have : IsIso (B.inclusion.map (fieldObj B hk k hk).hom) := by
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [DCAG.Groupoids.specMap_algebraMap_self]
    infer_instance
  infer_instance

/-- The isomorphism `X ×_k Spec k ≅ X`. -/
def fieldSelfIso : baseChange B hX hk f (fieldObj B hk k hk) ≅ B.inclusion.obj (B.obj hX) :=
  asIso (pullback.fst (B.inclusion.map f) (B.inclusion.map (fieldObj B hk k hk).hom))

/-- The isomorphism `Pic⁰(X) ≅ Pic⁰(X_k)` for `X_k = X ×_k Spec k`. -/
def picardDegreeZeroFieldSelfAddEquiv (hdim : topologicalKrullDim X ≤ 1) :
    picardDegreeZero k (B.inclusion.map f) hdim ≃+
      picardDegreeZero k (fieldCurve B hX hk f k hk)
        (topologicalKrullDim_fieldCurve_le B hX hk f k hk) :=
  DCAG.PicardCurve.picardDegreeZeroAddEquivOfDegree
    ((DCAG.GluePicard.picardModelAddEquiv X.toRingedSpace).symm.trans
      ((DCAG.Picard.schemePullbackClassAddEquiv (fieldSelfIso B hX hk f)).trans
        (DCAG.GluePicard.picardModelAddEquiv
          (baseChange B hX hk f (fieldObj B hk k hk)).toRingedSpace)))
    (fun x ↦ (DCAG.PicardCurve.picardDegree_schemePullbackClass_of_isPullback
      (isPullback_fieldCurve B hX hk f k hk) hdim
      (topologicalKrullDim_fieldCurve_le B hX hk f k hk)
      ((DCAG.GluePicard.picardModelAddEquiv X.toRingedSpace).symm x)).trans
        (congrArg (picardDegree k (B.inclusion.map f) hdim) (AddEquiv.apply_symm_apply _ x)))

/-- The isomorphism `J(k) ≅ Pic⁰(X)` for the Jacobian `J` of `X`. -/
def jacobianPointsAddEquiv (hdim : topologicalKrullDim X ≤ 1) :
    Additive (𝟙_ (Over (Spec (.of k))) ⟶ (jacobianGrp B hX hk f σ hσ).X) ≃+
      picardDegreeZero k (B.inclusion.map f) hdim :=
  (jacobianPointsAddEquivFieldSelf B hX hk f σ hσ).trans
    (picardDegreeZeroFieldSelfAddEquiv B hX hk f hdim).symm

end DCAG.PicardFunctor
