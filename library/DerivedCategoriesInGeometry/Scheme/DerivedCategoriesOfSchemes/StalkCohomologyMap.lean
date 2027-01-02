/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/StalkCohomologyMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMap
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison
public import Preliminaries.Tags.StacksAttribute

/-!
# The pointwise base-change map on stalkwise cohomology

Let `f : X ⟶ S`, `g : S' ⟶ S`, `f' : X' ⟶ S'` and `g' : X' ⟶ X` form a commutative square of
schemes, let `K` and `K'` be objects of `D(𝒪_X)` and `D(𝒪_{X'})`, and let `φ : L(g')^* K ⟶ K'`. At a
point `x'` of `X'` and in the degree `n` this induces the base change map on cohomology

```
H^n(K_{g' x'} ⊗ᴸ_{𝒪_{S, f(g' x')}} 𝒪_{S', f' x'}) ⊗_{𝒪_{X, g' x'} ⊗ 𝒪_{S', f' x'}} 𝒪_{X', x'}
  ⟶ H^n(K'_{x'})
```

([Stacks, Tag 0DJ7]).

## Main definitions

* `AlgebraicGeometry.baseStalkMap`: the map of base stalk rings
  `𝒪_{S, f(g' x')} ⟶ 𝒪_{S', f' x'}` attached to the square.
* `AlgebraicGeometry.baseChangeCohomologyMap`: this map.

## Main results

* `AlgebraicGeometry.stalkMap_square`: the four stalk maps of the square commute, which is what
  makes the four local rings a commutative square of rings.
* `AlgebraicGeometry.baseChangeCohomologyMap_comp`: the map is natural in the target of `φ`.

## References

* [Stacks, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingTheory.TorIndependence
open scoped TensorProduct
open scoped ChangeOfRings

universe u w'

namespace AlgebraicGeometry

attribute [local instance] instHasDerivedCategoryRingedSpaceModules

/-- The base stalk map of a commutative square of schemes. For a commutative square with
`f : X ⟶ S`, `g : S' ⟶ S`, `f' : X' ⟶ S'`, `g' : X' ⟶ X` and a point `x'` of `X'`, the two
images of `x'` in `S` agree, and the stalk map of `g` transported along that agreement is a ring
map `𝒪_{S, f(g' x')} ⟶ 𝒪_{S', f' x'}`. -/
def baseStalkMap {X X' S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (f' : X' ⟶ S') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g) (x' : X') :
    S.presheaf.stalk (f (g' x')) →+* S'.presheaf.stalk (f' x') :=
  ((S.presheaf.stalkCongr (.of_eq (congrArg (fun h : X' ⟶ S ↦ h x') w))).hom ≫
    g.stalkMap (f' x')).hom

/-- The square of stalk rings of a commutative square of schemes commutes. Going round by
`X` and going round by `S'` give the same ring map `𝒪_{S, f(g' x')} ⟶ 𝒪_{X', x'}`. -/
theorem stalkMap_square {X X' S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (f' : X' ⟶ S') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g) (x' : X') :
    (g'.stalkMap x').hom.comp (f.stalkMap (g' x')).hom =
      (f'.stalkMap x').hom.comp (baseStalkMap f g f' g' w x') := by
  have h := congrArg CommRingCat.Hom.hom
    (Scheme.Hom.stalkMap_congr_hom (g' ≫ f) (f' ≫ g) w x')
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h
  dsimp [baseStalkMap]
  rw [← RingHom.comp_assoc]
  exact h

/-- [Stacks, Tag 0DJ7]. For a commutative square of schemes, a morphism `φ : L(g')^*K ⟶ K'` and a
point `x'` of `X'`, the map `H^n(K_{g' x'} ⊗ᴸ_R R') ⊗_{A ⊗_R R'} A' ⟶ H^n(K'_{x'})` that `φ`
induces, where `R = 𝒪_{S, f(g' x')}`, `R' = 𝒪_{S', f' x'}`, `A = 𝒪_{X, g' x'}` and
`A' = 𝒪_{X', x'}`. -/
@[stacks 0DJ7]
def baseChangeCohomologyMap {X X' S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (f' : X' ⟶ S') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
    [HasDerivedCategory.{w'} X.Modules] [HasDerivedCategory.{w'} X'.Modules]
    (K : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (φ : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      g'.toLRSHom.toShHom).obj K ⟶ K')
    (x' : X')
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S.presheaf.stalk (f (g' x'))))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk (g' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S'.presheaf.stalk (f' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X'.presheaf.stalk x'))]
    (n : ℤ) :=
  let R := S.presheaf.stalk (f (g' x'))
  let A := X.presheaf.stalk (g' x')
  let R' := S'.presheaf.stalk (f' x')
  let A' := X'.presheaf.stalk x'
  let a := (f.stalkMap (g' x')).hom
  let b := baseStalkMap f g f' g' w x'
  let c := (g'.stalkMap x').hom
  let d := (f'.stalkMap x').hom
  letI : Algebra R A := a.toAlgebra
  letI : Algebra R R' := b.toAlgebra
  letI : Algebra R A' := (c.comp a).toAlgebra
  letI : Algebra A A' := c.toAlgebra
  letI : Algebra R' A' := d.toAlgebra
  letI : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R R' A' :=
    IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' w x')
  Classical.choose (existsUnique_baseChangeCohomologyMap
    (R := R) (A := A) (R' := R') (A' := A')
    ((derivedStalkFunctor (g' x')).obj K) ((derivedStalkFunctor x').obj K')
    ((derivedPullbackStalkIso g' x').inv.app K ≫ (derivedStalkFunctor x').map φ) n).exists

/-- The value of a functor at a composite, after a morphism, with the other bracketing. -/
private theorem comp_map_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y Z : C} {W : D} (α : W ⟶ F.obj X) (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    α ≫ F.map (φ ≫ ψ) = (α ≫ F.map φ) ≫ F.map ψ := by
  rw [F.map_comp, Category.assoc]

/-- The base-change map on cohomology for a commutative square of rings is natural in the target:
that of `φ ≫ ψ` is that of `φ` followed by the map that `ψ` induces on cohomology. -/
private theorem choose_ringBaseChangeCohomologyMap_comp {R A R' A' : Type u}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
    [IsScalarTower R A A'] [IsScalarTower R R' A']
    [HasDerivedCategory.{w'} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w'} (ModuleCat.{u} R')] [HasDerivedCategory.{w'} (ModuleCat.{u} A')]
    (K : DerivedCategory (ModuleCat.{u} A)) {K' K'' : DerivedCategory (ModuleCat.{u} A')}
    (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')).functor.obj K ⟶ K') (ψ : K' ⟶ K'')
    {χ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')).functor.obj K ⟶ K''} (hχ : χ = φ ≫ ψ) (n : ℤ) :
    Classical.choose (existsUnique_baseChangeCohomologyMap
        (R := R) (R' := R') K K'' χ n).exists =
      Classical.choose (existsUnique_baseChangeCohomologyMap
        (R := R) (R' := R') K K' φ n).exists ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).map ψ := by
  subst hχ
  have h₁ := Classical.choose_spec (existsUnique_baseChangeCohomologyMap
    (R := R) (R' := R') K K'' (φ ≫ ψ) n).exists
  have h₂ := Classical.choose_spec (existsUnique_baseChangeCohomologyMap
    (R := R) (R' := R') K K' φ n).exists
  let G := (ModuleCat.restrictScalars (algebraMap R' A')).mapDerivedCategory
  let J := DerivedCategory.homologyFunctor (ModuleCat.{u} R') n
  refine ModuleCat.ExtendScalars.hom_ext fun m ↦ (h₁ m).trans (Eq.trans ?_ (congrArg
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).map ψ).hom (h₂ m)).symm)
  have hc {X Y : DerivedCategory (ModuleCat.{u} R')} (α : X ⟶ Y) (β : Y ⟶ G.obj K')
      (γ : Y ⟶ G.obj K'') (h : γ = β ≫ G.map ψ) :
      J.map (α ≫ γ) = J.map (α ≫ β) ≫ J.map (G.map ψ) := by
    rw [h, ← Functor.map_comp, Category.assoc]
  let e := (ModuleCat.restrictScalars (algebraMap R' A')).mapDerivedCategoryHomologyIso n
  have hn (y : J.obj (G.obj K')) : (e.app K'').hom.hom ((J.map (G.map ψ)).hom y) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).map ψ).hom ((e.app K').hom.hom y) :=
    congrArg (fun t ↦ t.hom y) (e.hom.naturality ψ)
  exact (congrArg (fun t ↦ (e.app K'').hom.hom (t.hom m)) (hc _ _ _ (G.map_comp φ ψ))).trans (hn _)

/-- The pointwise base-change map is natural in the target of the scheme-level morphism:
composing `φ` with `ψ : K' ⟶ K''` composes the induced map with the stalkwise cohomology of
`ψ`. -/
theorem baseChangeCohomologyMap_comp {X X' S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (f' : X' ⟶ S') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
    [HasDerivedCategory.{w'} X.Modules] [HasDerivedCategory.{w'} X'.Modules]
    (K : DerivedCategory X.Modules) (K' K'' : DerivedCategory X'.Modules)
    (φ : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      g'.toLRSHom.toShHom).obj K ⟶ K')
    (ψ : K' ⟶ K'') (x' : X')
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S.presheaf.stalk (f (g' x'))))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk (g' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S'.presheaf.stalk (f' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X'.presheaf.stalk x'))]
    (n : ℤ) :
    baseChangeCohomologyMap f g f' g' w K K'' (φ ≫ ψ) x' n =
      baseChangeCohomologyMap f g f' g' w K K' φ x' n ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} (X'.presheaf.stalk x')) n).map
          ((derivedStalkFunctor x').map ψ) := by
  let a := (f.stalkMap (g' x')).hom
  let b := baseStalkMap f g f' g' w x'
  let c := (g'.stalkMap x').hom
  let d := (f'.stalkMap x').hom
  let _ : Algebra _ _ := a.toAlgebra
  let _ : Algebra _ _ := b.toAlgebra
  let _ : Algebra _ _ := (c.comp a).toAlgebra
  let _ : Algebra _ _ := c.toAlgebra
  let _ : Algebra _ _ := d.toAlgebra
  have : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
    (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
    (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' w x')
  exact choose_ringBaseChangeCohomologyMap_comp _ _ _ (comp_map_comp _ _ _ _) n

end AlgebraicGeometry
