/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeAffineModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PullbackStructureSheafComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.GlobalDerivedHomBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedBaseChangeComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeComp

/-!
# Cohomology and base change over an affine base: a finite projective model

Let `U` have affine underlying scheme `Spec R`, let `f : X ⟶ U` be a morphism of algebraic spaces
and `𝒢^•` a complex of `𝒪_X`-modules. For a commutative square over `g : U' ⟶ U` with `U'` affine,
`R' = Γ(U', 𝒪)`, the *pullback map*

`RΓ(X, 𝒢^•) ⊗ᴸ_R R' ⟶ RΓ(X', (g')^*𝒢^•)`

is the base change map of `RΓ` followed by `RΓ(X', -)` of the comparison `L(g')^*𝒢^• ⟶ (g')^*𝒢^•`
of the derived with the degreewise pullback. These maps are transitive along stacked squares.

When `RΓ(X, 𝒢^•) ≅ M^•` for a bounded complex `M^•` of finite projective `R`-modules and every
pullback map is invertible, the isomorphisms `RΓ(X', (g')^*𝒢^•) ≅ M^• ⊗_R R'` they induce are
functorial in `R'` ([Stacks, Tag 0A1Q]).

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackQComparison`: `Lg^*𝒢^• ⟶ g^*𝒢^•`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackQComparison_comp`: the comparisons compose.

## References

* [Stacks Project, Tag 0A1Q](https://stacks.math.columbia.edu/tag/0A1Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace DCAG.CategoryTheory.BaseChange

/-- An identity of composites of natural transformations, the form in which the comparisons of
derived with degreewise pullbacks compose. -/
theorem comparison_comp_assemble {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {A B C₁ E : C} {F T Z P Bc Cc : D} (x₁ : A ⟶ B) (ℓ₁ : B ⟶ C₁) (y₁ : C₁ ≅ E)
    (ℓ₂ : L.obj C₁ ⟶ F) (y₂ : F ⟶ T) (z : T ⟶ Z) (c₀ : L.obj A ⟶ P) (xc : P ⟶ Bc)
    (c₁ : L.obj B ⟶ Bc) (ℓc : Bc ⟶ Cc) (γ : F ⟶ Cc) (yc : Cc ⟶ Z)
    (hn : L.map x₁ ≫ c₁ = c₀ ≫ xc) (hc : c₁ ≫ ℓc = L.map ℓ₁ ≫ ℓ₂ ≫ γ)
    (hq : γ ≫ yc = y₂ ≫ z) :
    L.map (x₁ ≫ ℓ₁ ≫ y₁.hom) ≫ (L.map y₁.inv ≫ ℓ₂ ≫ y₂) ≫ z = c₀ ≫ xc ≫ ℓc ≫ yc := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← L.map_comp_assoc y₁.hom, Iso.hom_inv_id, L.map_id, Category.id_comp, ← hq,
    ← reassoc_of% hc, reassoc_of% hn]

end DCAG.CategoryTheory.BaseChange

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section ComparisonComp

variable {X X' X'' : AlgebraicSpaces B S hS}

/-- **The comparisons of derived with degreewise pullbacks compose**: along `h ≫ g`, the
comparison is `Lh^*` of the one along `g` followed by the one along `h`, through the composition
laws of derived and of degreewise pullbacks. -/
theorem smallEtaleDerivedPullbackQComparison_comp (h : X'' ⟶ X') (g : X' ⟶ X)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) :
    (smallEtaleDerivedModulePullback B S hS h).map (smallEtaleDerivedPullbackQComparison g G) ≫
        smallEtaleDerivedPullbackQComparison h
          (((DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
            (X := smallEtaleRingedTopos B S hS X') (Y := smallEtaleRingedTopos B S hS X)
            (smallEtaleRingedToposHom B S hS g).toModulesHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj G) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (smallEtaleModulePullbackCompIso B S hS h g) (ComplexShape.up ℤ)).hom.app G) =
      (smallEtaleDerivedModulePullbackCompIso B S hS h g).hom.app (DerivedCategory.Q.obj G) ≫
        smallEtaleDerivedPullbackQComparison (h ≫ g) G := by
  have hc := smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS h g
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj G)
  rw [smallEtaleUnderivedPullbackCompIso_eq] at hc
  have hq : DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
      (smallEtaleModulePullbackCompIso B S hS h g) (ComplexShape.up ℤ)).hom.app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj G)) ≫
      (DerivedCategory.quotientCompQhIso _).hom.app _ =
      (DerivedCategory.quotientCompQhIso _).hom.app _ ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (smallEtaleModulePullbackCompIso B S hS h g) (ComplexShape.up ℤ)).hom.app G) :=
    DerivedCategory.quotientCompQhIso_hom_naturality _
  exact DCAG.CategoryTheory.BaseChange.comparison_comp_assemble
    (smallEtaleDerivedModulePullback B S hS h)
    ((smallEtaleDerivedModulePullback B S hS g).map
      ((DerivedCategory.quotientCompQhIso _).inv.app G))
    ((smallEtaleDerivedModulePullbackComparison B S hS g).app
      ((HomotopyCategory.quotient _ _).obj G))
    ((DerivedCategory.quotientCompQhIso _).app _)
    _ _ _ _ _ _ _ _ _
    ((smallEtaleDerivedModulePullbackCompIso B S hS h g).hom.naturality
      ((DerivedCategory.quotientCompQhIso _).inv.app G)) hc hq

end ComparisonComp

section Bridge

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
  (g' : X' ⟶ X)

/-- For `φ : L(g')^*K ⟶ K₁` let `Lg^*Rf_*K ⟶ Rf'_*K₁` be the base change map followed by `Rf'_*φ`
([Stacks, Tag 0DKH]). Followed by `Rf'_*ψ` it is the map attached to `φ ≫ ψ`. -/
theorem smallEtaleDerivedBaseChangeComp_comp (w : g' ≫ f = f' ≫ g)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    {K₁ K₂ : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X'))}
    (φ : (smallEtaleDerivedModulePullback B S hS g').obj K ⟶ K₁) (ψ : K₁ ⟶ K₂) :
    smallEtaleDerivedBaseChangeComp B S hS f g f' g' w K K₁ φ ≫
        (derivedPushforward (X := smallEtaleRingedTopos B S hS _)
          (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f')).map ψ =
      smallEtaleDerivedBaseChangeComp B S hS f g f' g' w K K₂ (φ ≫ ψ) := by
  unfold smallEtaleDerivedBaseChangeComp
  rw [Functor.map_comp, Category.assoc]

end Bridge

end AlgebraicGeometry.Space

end
