/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/TensorBaseChange/
StalkComplexCriterion.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.ModelHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.SchemeToRing

/-!
# The base change map on cohomology at a map of complexes, on stalks

For complexes `𝒩` on `X` and `𝒵` on `X'` and a map of complexes `g'^*𝒩 ⟶ 𝒵`, the base change map on
cohomology ([Stacks, Tag 0DJ7]) at the composite `L(g')^*𝒩 ⟶ g'^*𝒩 ⟶ 𝒵` is invertible exactly when
the ring-level base change map at the stalk complexes is, the stalk of `g'^*𝒩` being identified
with the base change of the stalk of `𝒩`.

## Main results

* `AlgebraicGeometry.isIso_baseChangeCohomologyMap_complex_iff`: the base change map in degree `n`
  at the composite `L(g')^*𝒩 ⟶ g'^*𝒩 ⟶ 𝒵` is invertible at `x'` if and only if the ring-level base
  change map of the stalk complexes is invertible in degree `n`.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings
open RingTheory.TorIndependence

universe u


namespace AlgebraicGeometry

/-- The stalk at `x`, on complexes. -/
local notation "stalkC[" x "]" => Functor.mapHomologicalComplex
  (DCAG.ModuleSkyscraper.modulesStalkFunctor _ x) (ComplexShape.up ℤ)

attribute [local instance] HasDerivedCategory.standard

variable {X X' S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X)
  (w : g' ≫ f = f' ≫ g)

/-- If `a ≫ b ≫ c = s ≫ e₁.hom ≫ e₂.hom` for isomorphisms `e₁` and `e₂`, then
`s = a ≫ b ≫ c ≫ e₂.inv ≫ e₁.inv`. -/
theorem eq_comp_inv_inv_of_eq {C : Type*} [Category C] {X Y Z W U V : C} (s : X ⟶ Y)
    (e₁ : Y ≅ Z) (e₂ : Z ≅ W) (a : X ⟶ U) (b : U ⟶ V) (c : V ⟶ W)
    (h : a ≫ b ≫ c = s ≫ e₁.hom ≫ e₂.hom) : s = a ≫ b ≫ c ≫ e₂.inv ≫ e₁.inv := by
  rw [← Category.assoc b, ← Category.assoc a, h]; simp

/-- The characterization of the derived stalk comparison, solved for the stalk of the
comparison of the derived pullback with the degreewise pullback. -/
theorem derivedStalkFunctor_map_pullbackComparisonOnComplex (x : X')
    (P : CochainComplex X.Modules ℤ) :
    (derivedStalkFunctor x).map (pullbackComparisonOnComplex g' P) =
      (derivedPullbackStalkIso g' x).hom.app (DerivedCategory.Q.obj P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (g'.stalkMap x).hom).functor.map ((DCAG.ModuleSkyscraper.modulesStalkFunctor X
            (g' x)).mapDerivedCategoryFactors.hom.app P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (g'.stalkMap x).hom).comparison.app (((DCAG.ModuleSkyscraper.modulesStalkFunctor X
            (g' x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (DCAG.ModuleSkyscraper.pullbackStalkIso g' x) (ComplexShape.up ℤ)).hom.app P) ≫
        (DCAG.ModuleSkyscraper.modulesStalkFunctor X' x).mapDerivedCategoryFactors.inv.app
          (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
  have C := derivedPullbackStalkIso_comp_comparison g' x P
  exact eq_comp_inv_inv_of_eq _ ((DCAG.ModuleSkyscraper.modulesStalkFunctor X'
    x).mapDerivedCategoryFactors.app (((Scheme.Modules.pullback g').mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))
    (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
      (DCAG.ModuleSkyscraper.pullbackStalkIso g' x).symm (ComplexShape.up ℤ)).app P)) _ _ _ C

/-- Given factorizations `spa = sp ≫ sa`, `qpa = qp ≫ qa` and
`sp = ιh ≫ Tf ≫ cmp ≫ qp ≫ fi`, retractions `ιi ≫ ιh = 𝟙` and `Tfi ≫ Tf = 𝟙`, and a commuting
square `fi ≫ sa = qa ≫ fi'`, the composites `Tfi ≫ ιi ≫ spa` and `(cmp ≫ qpa) ≫ fi'` agree. -/
theorem stalk_chase {C : Type*} [Category C] {P₀ P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ : C}
    (Tfi : P₀ ⟶ P₁) (ιi : P₁ ⟶ P₂) (ιh : P₂ ⟶ P₁) (Tf : P₁ ⟶ P₀) (sp : P₂ ⟶ P₃) (sa : P₃ ⟶ P₄)
    (spa : P₂ ⟶ P₄) (cmp : P₀ ⟶ Q₁) (qp : Q₁ ⟶ Q₂) (fi : Q₂ ⟶ P₃) (qa : Q₂ ⟶ Q₃) (qpa : Q₁ ⟶ Q₃)
    (fi' : Q₃ ⟶ P₄) (hspa : spa = sp ≫ sa) (hqpa : qpa = qp ≫ qa)
    (hst : sp = ιh ≫ Tf ≫ cmp ≫ qp ≫ fi) (h1 : ιi ≫ ιh = 𝟙 _) (h2 : Tfi ≫ Tf = 𝟙 _)
    (hn : fi ≫ sa = qa ≫ fi') :
    Tfi ≫ ιi ≫ spa = (cmp ≫ qpa) ≫ fi' := by
  rw [hspa, hqpa, hst]
  simp only [Category.assoc, hn, reassoc_of% h1, reassoc_of% h2]

/-- Under `derivedPullbackStalkIso`, the stalk at `x'` of a degreewise pullback followed by a map
`a` of complexes is the comparison of derived with termwise extension of scalars, followed by the
stalk of `a`. -/
theorem derivedPullbackStalkIso_inv_comp_map (𝒩 : CochainComplex X.Modules ℤ)
    (𝒵 : CochainComplex X'.Modules ℤ)
    (a : ((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj 𝒩 ⟶ 𝒵)
    (x' : X') :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        (g'.stalkMap x').hom).functor.map ((DCAG.ModuleSkyscraper.modulesStalkFunctor X
          (g' x')).mapDerivedCategoryFactors.inv.app 𝒩) ≫
      (derivedPullbackStalkIso g' x').inv.app (DerivedCategory.Q.obj 𝒩) ≫
        (derivedStalkFunctor x').map
          (pullbackComparisonOnComplex g' 𝒩 ≫ DerivedCategory.Q.map a) =
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        (g'.stalkMap x').hom).comparison.app (stalkC[g' x'].obj 𝒩) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (DCAG.ModuleSkyscraper.pullbackStalkIso g' x') (ComplexShape.up ℤ)).hom.app 𝒩 ≫
            stalkC[x'].map a)) ≫
      (DCAG.ModuleSkyscraper.modulesStalkFunctor X' x').mapDerivedCategoryFactors.inv.app 𝒵 := by
  refine stalk_chase _ _ ((derivedPullbackStalkIso g' x').hom.app (DerivedCategory.Q.obj 𝒩))
    _ _ _ _ _ _ _ _ _ _ (Functor.map_comp _ _ _) (Functor.map_comp _ _ _)
    (derivedStalkFunctor_map_pullbackComparisonOnComplex g' x' 𝒩) (Iso.inv_hom_id_app _ _) ?_ ?_
  · exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ (Iso.inv_hom_id_app _ _)).trans
      (CategoryTheory.Functor.map_id _ _))
  · exact
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor X' x').mapDerivedCategoryFactors.inv.naturality
        a).symm

/-- Let `a : g'^*𝒩 ⟶ 𝒵` be a map of complexes. The base change map
`AlgebraicGeometry.baseChangeCohomologyMap` at the composite `L(g')^*𝒩 ⟶ g'^*𝒩 ⟶ 𝒵` is an
isomorphism at `x'` in degree `n` if and only if the ring-level base change map of the stalk
complexes is one. -/
theorem isIso_baseChangeCohomologyMap_complex_iff (𝒩 : CochainComplex X.Modules ℤ)
    (𝒵 : CochainComplex X'.Modules ℤ)
    (a : ((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj 𝒩 ⟶ 𝒵)
    (x' : X') (n : ℤ) :
    letI := ((f.stalkMap (g' x')).hom).toAlgebra
    letI := (baseStalkMap f g f' g' w x').toAlgebra
    letI := (((g'.stalkMap x').hom).comp ((f.stalkMap (g' x')).hom)).toAlgebra
    letI := ((g'.stalkMap x').hom).toAlgebra
    letI := ((f'.stalkMap x').hom).toAlgebra
    letI : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
        (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
        (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' w x')
    IsIso (baseChangeCohomologyMap f g f' g' w (DerivedCategory.Q.obj 𝒩) (DerivedCategory.Q.obj 𝒵)
        (pullbackComparisonOnComplex g' 𝒩 ≫ DerivedCategory.Q.map a) x' n) ↔
      IsIso (ringBaseChangeCohomologyMap (R := S.presheaf.stalk (f (g' x')))
        (R' := S'.presheaf.stalk (f' x'))
        (DerivedCategory.Q.obj (stalkC[g' x'].obj 𝒩)) (DerivedCategory.Q.obj (stalkC[x'].obj 𝒵))
        (alphaH _ _ _ ≫ DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (DCAG.ModuleSkyscraper.pullbackStalkIso g' x') (ComplexShape.up ℤ)).hom.app 𝒩 ≫
          stalkC[x'].map a)) n) := by
  let := ((f.stalkMap (g' x')).hom).toAlgebra
  let := (baseStalkMap f g f' g' w x').toAlgebra
  let := (((g'.stalkMap x').hom).comp ((f.stalkMap (g' x')).hom)).toAlgebra
  let := ((g'.stalkMap x').hom).toAlgebra
  let := ((f'.stalkMap x').hom).toAlgebra
  let : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' w x')
  exact (isIso_chosenBaseChangeMap_iff_of_iso
    ((DCAG.ModuleSkyscraper.modulesStalkFunctor X (g' x')).mapDerivedCategoryFactors.app 𝒩).symm
    ((DCAG.ModuleSkyscraper.modulesStalkFunctor X' x').mapDerivedCategoryFactors.app 𝒵).symm
    _ _ (derivedPullbackStalkIso_inv_comp_map g' 𝒩 𝒵 a x') n).symm.trans
      (isIso_choose_ringBaseChangeCohomologyMap_iff _ _ _ n)

end AlgebraicGeometry
