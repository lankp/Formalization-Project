/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/DegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.CohomologyOfSchemes.Vanishing
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.CoefficientBaseChangeCartesian
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Functions on projective space

For the structure morphism `f : ℙⁿ_S ⟶ S` over a scheme `S` and an affine open `V` of `S` the
homomorphism `Γ(S, V) ⟶ Γ(ℙⁿ_S, f⁻¹(V))` is an isomorphism.

## Main results

* `isIso_appTop_structureMorphism_projectiveSpaceOver`: the case of an affine scheme `S` and
  `V = S`.
* `isIso_app_structureMorphism_projectiveSpaceOver`: the general case.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XT, 01XW
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Isomorphisms on functions -/

/-- An isomorphism of schemes is an isomorphism on global functions. -/
private theorem isIso_appTop_hom {X Y : Scheme.{u}} (e : X ≅ Y) : IsIso e.hom.appTop :=
  inferInstanceAs (IsIso (Scheme.Γ.map e.hom.op))

/-- If `f` and `f'` are isomorphic morphisms and `f'` is an isomorphism on global functions, then so
is `f`. -/
theorem isIso_appTop_of_sq {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (α : X ≅ X') (β : Y ≅ Y') (hsq : f ≫ β.hom = α.hom ≫ f') (hf' : IsIso f'.appTop) :
    IsIso f.appTop := by
  have := isIso_appTop_hom α
  have := isIso_appTop_hom β
  have key : β.hom.appTop ≫ f.appTop = f'.appTop ≫ α.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hsq]
  have h : f.appTop = inv β.hom.appTop ≫ f'.appTop ≫ α.hom.appTop := by
    rw [← key, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- If the restriction of `f` to an open `U` of the target is an isomorphism on global functions,
then `f` is an isomorphism on the functions over `U`. -/
theorem isIso_app_of_isIso_appTop_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (h : IsIso ((f ∣_ U).appTop)) : IsIso (f.app U) := by
  replace h : IsIso ((f ∣_ U).app ⊤) := h
  rw [morphismRestrict_app'] at h
  rw [Scheme.Hom.app_eq_appLE]
  exact (Scheme.Hom.appLE_congr f _ (Scheme.Opens.ι_image_top U)
    (Scheme.Opens.ι_image_top (f ⁻¹ᵁ U)) (fun g ↦ IsIso g)).mp h

/-! ### Affine bases -/

/-- The homomorphism from `R` to the polynomials of degree zero is `polyDegreeZeroHom`. -/
theorem polyDegreeZeroHom_eq (R : Type u) [CommRing R] (n : ℕ) :
    CommRingCat.ofHom ((GradedRing.projZeroRingHom'
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).comp
      (algebraMap R (MvPolynomial (Fin (n + 1)) R)))
      = DCAG.ProjectiveCohomology.polyDegreeZeroHom R n := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
  change ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.C r)) 0 : MvPolynomial (Fin (n + 1)) R) = MvPolynomial.C r
  exact DirectSum.decompose_of_mem_same _
    ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r))

/-- The homomorphism from `R` to the global functions on `ℙⁿ_{Spec R}` is an isomorphism. -/
theorem isIso_appTop_structureMorphism_projectiveSpaceOverRing (n : ℕ) (R : CommRingCat.{u}) :
    IsIso ((projectiveSpaceOverRing n R ↘ Spec R).appTop) := by
  have hname : DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R n
      = DCAG.ProjectiveCohomology.projModelToSpec R n :=
    congrArg (fun φ ↦ AlgebraicGeometry.Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫ Spec.map φ)
      (polyDegreeZeroHom_eq R n)
  have hcomp : IsIso ((Scheme.ΓSpecIso R).inv ≫
      (DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R n).appTop) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact DCAG.ProjectiveSpace.Cohomology.bijective_coeffToGlobalSections R n
  have hproj : IsIso ((DCAG.ProjectiveCohomology.projModelToSpec R n).appTop) := by
    rw [← hname]
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso R).inv _
  rw [← DCAG.ProjectiveCohomology.projModelIso_hom_structureMorphism R n,
    Scheme.Hom.comp_appTop] at hproj
  replace hproj : IsIso ((projectiveSpaceOverRing n R ↘ Spec R).appTop ≫
    (DCAG.ProjectiveCohomology.projModelIso (R : Type u) n).hom.appTop) := hproj
  have := isIso_appTop_hom (DCAG.ProjectiveCohomology.projModelIso (R : Type u) n)
  exact IsIso.of_isIso_comp_right _
    (DCAG.ProjectiveCohomology.projModelIso (R : Type u) n).hom.appTop

/-- For an affine scheme `S` the global functions on `S` and on `ℙⁿ_S` agree. -/
theorem isIso_appTop_structureMorphism_projectiveSpaceOver (n : ℕ) (S : Scheme.{u})
    [IsAffine S] : IsIso ((projectiveSpaceOver n S ↘ S).appTop) := by
  have : IsIso (projectiveSpaceOverMap n S.isoSpec.hom) :=
    (isPullback_projectiveSpaceOverMap n S.isoSpec.hom).isIso_fst_of_isIso
  refine isIso_appTop_of_sq _ (projectiveSpaceOver n (Spec Γ(S, ⊤)) ↘ Spec Γ(S, ⊤))
    (asIso (projectiveSpaceOverMap n S.isoSpec.hom)) S.isoSpec ?_
    (isIso_appTop_structureMorphism_projectiveSpaceOverRing n Γ(S, ⊤))
  rw [asIso_hom]
  exact (projectiveSpaceOverMap_fst n S.isoSpec.hom).symm

/-! ### General bases -/

/-- For an affine open `V` of `S` and `f : ℙⁿ_S ⟶ S` the homomorphism `Γ(S, V) ⟶ Γ(ℙⁿ_S, f⁻¹(V))` is
an isomorphism. -/
@[stacks 01XW "degree zero and d = 0, on affine opens"]
theorem isIso_app_structureMorphism_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) {V : S.Opens}
    (hV : IsAffineOpen V) : IsIso ((projectiveSpaceOver n S ↘ S).app V) := by
  have hA := isPullback_morphismRestrict (projectiveSpaceOver n S ↘ S) V
  have hB := (isPullback_projectiveSpaceOverMap n V.ι).flip
  have : IsAffine V.toScheme := hV
  refine isIso_app_of_isIso_appTop_morphismRestrict _ _ ?_
  refine isIso_appTop_of_sq _ (projectiveSpaceOver n V.toScheme ↘ V.toScheme)
    (hA.isoIsPullback _ _ hB) (Iso.refl _) ?_
    (isIso_appTop_structureMorphism_projectiveSpaceOver n V.toScheme)
  rw [Iso.refl_hom, Category.comp_id]
  exact (IsPullback.isoIsPullback_hom_fst _ _ hA hB).symm

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
