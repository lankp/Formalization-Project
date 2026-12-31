/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/TensorBaseChange/StalkLocalization.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapConstruction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.StalkComplexCriterion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorOnModels
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.Pullback.StalkCartesian

/-!
# The local ring of a fibre product is a localization

For a cartesian square of schemes and a point `x'` of `X' = X ×_S S'`, the local ring `𝒪_{X',x'}`
is a localization of `𝒪_{X,x} ⊗_{𝒪_{S,s}} 𝒪_{S',s'}`, as an algebra through the ring map of
[Stacks, Tag 0DJ7].

## Main results

* `AlgebraicGeometry.exists_isLocalization_stalk`: the local ring `𝒪_{X',x'}` is a localization of
  `𝒪_{X,x} ⊗_{𝒪_{S,s}} 𝒪_{S',s'}`.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

open RingTheory.TorIndependence

/-- A ring map `A ⊗[R] R' →+* A'` whose restrictions to `A` and to `R'` are the algebra maps
equals `baseChangeTensorRingMap`. -/
theorem baseChangeTensorRingMap_eq_of_comp {R A R' A' : Type u}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
    [IsScalarTower R A A'] [IsScalarTower R R' A'] (φ : A ⊗[R] R' →+* A')
    (hl : φ.comp Algebra.TensorProduct.includeLeftRingHom = algebraMap A A')
    (hr : φ.comp Algebra.TensorProduct.includeRight.toRingHom = algebraMap R' A') :
    φ = baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A') := by
  refine RingHom.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul a r =>
    have ht : a ⊗ₜ[R] r = Algebra.TensorProduct.includeLeftRingHom a *
        Algebra.TensorProduct.includeRight.toRingHom r := by
      change a ⊗ₜ[R] r = (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] r)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht, map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply φ, hl, hr, ← ht,
      baseChangeTensorRingMap_tmul]

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- For a cartesian square, some ring map from the tensor product of the local rings at the
images of `x'` to `𝒪_{X', x'}` extends the maps of local rings of `g'` and `f'` and is a
localization. -/
theorem exists_ringHom_isLocalization_stalk (hpb : IsPullback g' f' f g) (x' : X') :
    letI := ((f.stalkMap (g' x')).hom).toAlgebra
    letI := (baseStalkMap f g f' g' hpb.w x').toAlgebra
    ∃ φ : X.presheaf.stalk (g' x') ⊗[S.presheaf.stalk (f (g' x'))] S'.presheaf.stalk (f' x')
        →+* X'.presheaf.stalk x',
      φ.comp Algebra.TensorProduct.includeLeftRingHom = (g'.stalkMap x').hom ∧
      φ.comp Algebra.TensorProduct.includeRight.toRingHom = (f'.stalkMap x').hom ∧
      letI := φ.toAlgebra
      ∃ M : Submonoid (X.presheaf.stalk (g' x') ⊗[S.presheaf.stalk (f (g' x'))]
        S'.presheaf.stalk (f' x')), IsLocalization M (X'.presheaf.stalk x') := by
  have hb : baseStalkMap f g f' g' hpb.w x' = (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z)
      (congrArg (fun k : X' ⟶ S ↦ k.base x') hpb.w)) ≫ g.stalkMap (f'.base x')).hom := by
    rw [baseStalkMap, stalkCongr_of_eq]
    exact congrArg (fun k : X' ⟶ S ↦ k x') hpb.w
  generalize baseStalkMap f g f' g' hpb.w x' = b at hb ⊢
  subst hb
  exact BaseChangeStalk.cartesian_stalk_isLocalization g' f' f g hpb x'

/-- The local ring of a fibre product is a localization of the tensor product of the local rings,
for the ring map of the square along which the map of [Stacks, Tag 0DJ7] is linear. -/
theorem exists_isLocalization_stalk (hpb : IsPullback g' f' f g) (x' : X') :
    letI := ((f.stalkMap (g' x')).hom).toAlgebra
    letI := (baseStalkMap f g f' g' hpb.w x').toAlgebra
    letI := (((g'.stalkMap x').hom).comp ((f.stalkMap (g' x')).hom)).toAlgebra
    letI := ((g'.stalkMap x').hom).toAlgebra
    letI := ((f'.stalkMap x').hom).toAlgebra
    letI : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
        (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
        (X'.presheaf.stalk x') :=
      IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' hpb.w x')
    letI := (baseChangeTensorRingMap (R := S.presheaf.stalk (f (g' x')))
      (A := X.presheaf.stalk (g' x')) (R' := S'.presheaf.stalk (f' x'))
      (A' := X'.presheaf.stalk x')).toAlgebra
    ∃ M : Submonoid (X.presheaf.stalk (g' x') ⊗[S.presheaf.stalk (f (g' x'))]
      S'.presheaf.stalk (f' x')), IsLocalization M (X'.presheaf.stalk x') := by
  obtain ⟨φ, hl, hr, M, hM⟩ := exists_ringHom_isLocalization_stalk hpb x'
  let := ((f.stalkMap (g' x')).hom).toAlgebra
  let := (baseStalkMap f g f' g' hpb.w x').toAlgebra
  let := (((g'.stalkMap x').hom).comp ((f.stalkMap (g' x')).hom)).toAlgebra
  let := ((g'.stalkMap x').hom).toAlgebra
  let := ((f'.stalkMap x').hom).toAlgebra
  let : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
      (X'.presheaf.stalk x') :=
    IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' hpb.w x')
  rw [baseChangeTensorRingMap_eq_of_comp (R := S.presheaf.stalk (f (g' x')))
    (A := X.presheaf.stalk (g' x')) (R' := S'.presheaf.stalk (f' x'))
    (A' := X'.presheaf.stalk x') φ hl hr] at hM
  exact ⟨M, hM⟩

end AlgebraicGeometry
