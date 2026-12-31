/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/PushedForwardBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula

/-!
# The direct image of a base change map and the projection formula

Let `Lf : S ⥤ T`, `Lg : S ⥤ S'`, `Lg' : T ⥤ T'` and `Lf' : S' ⥤ T'` be the functors of a commutative
square, with right adjoints, and let `A, B, A', B'` be bifunctors on `S, T, S', T'` with compatible
comparisons along the four functors. Let `𝟙'` and `𝟙''` be units of `A'` and `B'`, and let
`J = Rg 𝟙'` and `J' = Rg' 𝟙''`. Then `Rg` of the base change map `Lg(Rf K) ⟶ Rf'(Lg' K)` is given by
the projection formula map of `f` at `(K, J)`:

```
A(Rf K, J) ----Φ----> Rg(Lg(Rf K)) --------> Rg(Rf'(Lg' K)) ---ψ---> Rf(Rg'(Lg' K))
    |                                                                      ^
    | projection formula of f                                              | Rf(Φ')
    v                                                                      |
Rf(B(K, Lf J)) -----------------------Rf(B(K, τ))--------------------> Rf(B(K, J'))
```

Here `Φ` and `Φ'` are the projection formula maps of `g` and `g'` at the units, `τ : Lf J ⟶ J'` is
the base change map of the transposed square at `𝟙'`, and `ψ` is the comparison of the composite
right adjoints.

## Main definitions

* `DCAG.CategoryTheory.BaseChange.unitProjection`: the map `Φ_M : A(M, Rg 𝟙') ⟶ Rg(Lg M)`
* `DCAG.CategoryTheory.BaseChange.pushforwardSquare`: the map `ψ : Rf' ⋙ Rg ⟶ Rg' ⋙ Rf`
* `DCAG.CategoryTheory.BaseChange.transposedUnitBaseChange`: the map `τ : Lf(Rg 𝟙') ⟶ Rg' 𝟙''`

## Main results

* `DCAG.CategoryTheory.BaseChange.unitProjection_comp_map_comp_pushforwardSquare`: the diagram
  commutes

## References

* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace DCAG.CategoryTheory.BaseChange

open DCAG.AffineProjectionFormula

variable {S : Type*} {T : Type*} {S' : Type*} {T' : Type*}
  [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Rg : S' ⥤ S} {Lg' : T ⥤ T'} {Rg' : T' ⥤ T} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- The natural transformation `Rf' ⋙ Rg ⟶ Rg' ⋙ Rf`: the conjugate of the isomorphism
`Lf ⋙ Lg' ⟶ Lg ⋙ Lf'`. -/
def pushforwardSquare : Rf' ⋙ Rg ⟶ Rg' ⋙ Rf :=
  conjugateEquiv (adjg.comp adjf') (adjf.comp adjg') (squareCompositeIso eg ef).inv

/-- The comparison `ψ : Rf' ⋙ Rg ⟶ Rg' ⋙ Rf` is an isomorphism. -/
instance : IsIso (pushforwardSquare adjf adjf' adjg adjg' eg ef) := by
  unfold pushforwardSquare; infer_instance

section Unit

variable (A' : S' × S' ⥤ S') (A : S × S ⥤ S) (αg : A ⋙ Lg ⟶ Lg.prod Lg ⋙ A')
  (o' : S') (ρ' : Functor.prod' (𝟭 S') ((Functor.const S').obj o') ⋙ A' ⟶ 𝟭 S')

/-- The projection formula map `A(M, Rg 𝟙') ⟶ Rg(Lg M)` of `Lg ⊣ Rg` at the unit: the transpose of
`Lg(A(M, Rg 𝟙')) ⟶ A'(Lg M, Lg Rg 𝟙') ⟶ A'(Lg M, 𝟙') ⟶ Lg M`. -/
def unitProjection (M : S) : A.obj (M, Rg.obj o') ⟶ Rg.obj (Lg.obj M) :=
  adjg.homEquiv _ _ (αg.app (M, Rg.obj o') ≫ A'.map (𝟙 (Lg.obj M) ×ₘ adjg.counit.app o') ≫
    ρ'.app (Lg.obj M))

/-- The adjunct of `Φ_M` under `Lg ⊣ Rg` is the comparison
`Lg(A(M, Rg 𝟙')) ⟶ A'(Lg M, Lg Rg 𝟙')` followed by the counit in the second factor and the unit
constraint. -/
theorem homEquiv_symm_unitProjection (M : S) :
    (adjg.homEquiv _ _).symm (unitProjection adjg A' A αg o' ρ' M) =
      αg.app (M, Rg.obj o') ≫ A'.map (𝟙 (Lg.obj M) ×ₘ adjg.counit.app o') ≫
        ρ'.app (Lg.obj M) :=
  Equiv.symm_apply_apply _ _

/-- `Lg` of `Φ_M` followed by the counit is the comparison `Lg(A(M, Rg 𝟙')) ⟶ A'(Lg M, Lg Rg 𝟙')`
followed by the counit in the second factor and the unit constraint. -/
private theorem map_unitProjection_comp_counit (M : S) :
    Lg.map (unitProjection adjg A' A αg o' ρ' M) ≫ adjg.counit.app (Lg.obj M) =
      αg.app (M, Rg.obj o') ≫ A'.map (𝟙 (Lg.obj M) ×ₘ adjg.counit.app o') ≫
        ρ'.app (Lg.obj M) := by
  rw [← homEquiv_symm_unitProjection adjg A' A αg o' ρ' M, Adjunction.homEquiv_counit]

/-- `Φ` is natural in its argument. -/
theorem unitProjection_naturality {M M' : S} (h : M ⟶ M') :
    A.map (h ×ₘ 𝟙 (Rg.obj o')) ≫ unitProjection adjg A' A αg o' ρ' M' =
      unitProjection adjg A' A αg o' ρ' M ≫ Rg.map (Lg.map h) := by
  apply (adjg.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_unitProjection, homEquiv_symm_unitProjection]
  have h1 := αg.naturality (X := ((M, Rg.obj o') : S × S)) (Y := ((M', Rg.obj o') : S × S))
    (h ×ₘ 𝟙 (Rg.obj o'))
  have h2 := ρ'.naturality (Lg.map h)
  simp only [Functor.comp_map, Functor.prod_map, Functor.prod'_map,
    Functor.id_map, Functor.const_obj_map, Functor.id_obj, Functor.comp_obj, Functor.prod'_obj,
    Functor.const_obj_obj] at h1 h2
  rw [reassoc_of% h1, Category.assoc, Category.assoc, ← h2]
  congr 1
  rw [← A'.map_comp_assoc, ← A'.map_comp_assoc, prod_comp, prod_comp]
  congr 3
  · simp
  · simp

end Unit

section Square

variable (A : S × S ⥤ S) (A' : S' × S' ⥤ S') (B : T × T ⥤ T) (B' : T' × T' ⥤ T')
  (αf : A ⋙ Lf ⟶ Lf.prod Lf ⋙ B) (αf' : A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ B')
  (αg : A ⋙ Lg ⟶ Lg.prod Lg ⋙ A') (αg' : B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ B')
  (o' : S') (ρ' : Functor.prod' (𝟭 S') ((Functor.const S').obj o') ⋙ A' ⟶ 𝟭 S')
  (o'' : T') (ρ'' : Functor.prod' (𝟭 T') ((Functor.const T').obj o'') ⋙ B' ⟶ 𝟭 T')
  (u : Lf'.obj o' ⟶ o'')

/-- The base change map of the transposed square at the unit, followed by the unit comparison:
`τ : Lf(Rg 𝟙') ⟶ Rg'(Lf' 𝟙') ⟶ Rg' 𝟙''`. -/
def transposedUnitBaseChange : Lf.obj (Rg.obj o') ⟶ Rg'.obj o'' :=
  map adjg adjg' ef eg o' ≫ Rg'.map u

/-- Two maps into `Rf(Rg' W)` agree as soon as their adjuncts under the composite
`Lf ⋙ Lg' ⊣ Rg' ⋙ Rf` do. -/
theorem ext_of_comp_counit {X : S} {W : T'} (x y : X ⟶ Rf.obj (Rg'.obj W))
    (h : Lg'.map (Lf.map x ≫ adjf.counit.app _) ≫ adjg'.counit.app W =
      Lg'.map (Lf.map y ≫ adjf.counit.app _) ≫ adjg'.counit.app W) : x = y := by
  apply (adjf.homEquiv _ _).symm.injective
  apply (adjg'.homEquiv _ _).symm.injective
  simpa only [Adjunction.homEquiv_counit] using h

/-- The adjunct of the left-hand composite of the square, with `Φ` and the base change map replaced
by the maps that define them. -/
private theorem lhs_adjunct_eq (K : T) :
    Lg'.map (Lf.map (unitProjection adjg A' A αg o' ρ' (Rf.obj K) ≫
        Rg.map (map adjf adjf' eg ef K) ≫
          (pushforwardSquare adjf adjf' adjg adjg' eg ef).app (Lg'.obj K)) ≫
        adjf.counit.app _) ≫ adjg'.counit.app (Lg'.obj K) =
      (squareCompositeIso eg ef).inv.app (A.obj (Rf.obj K, Rg.obj o')) ≫
        Lf'.map (αg.app (Rf.obj K, Rg.obj o')) ≫
        Lf'.map (A'.map (𝟙 (Lg.obj (Rf.obj K)) ×ₘ adjg.counit.app o')) ≫
        Lf'.map (ρ'.app (Lg.obj (Rf.obj K))) ≫
        (squareCompositeIso eg ef).hom.app (Rf.obj K) ≫ Lg'.map (adjf.counit.app K) := by
  let x := unitProjection adjg A' A αg o' ρ' (Rf.obj K) ≫ Rg.map (map adjf adjf' eg ef K)
  have hψ : Lg'.map (Lf.map ((pushforwardSquare adjf adjf' adjg adjg' eg ef).app (Lg'.obj K))) ≫
      Lg'.map (adjf.counit.app _) ≫ adjg'.counit.app (Lg'.obj K) =
      (squareCompositeIso eg ef).inv.app _ ≫ Lf'.map (adjg.counit.app _) ≫ adjf'.counit.app _ := by
    have h := conjugateEquiv_counit (adjg.comp adjf') (adjf.comp adjg')
      (squareCompositeIso eg ef).inv (Lg'.obj K)
    rwa [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at h
  have hx : Lg'.map (Lf.map x) ≫ (squareCompositeIso eg ef).inv.app _ =
      (squareCompositeIso eg ef).inv.app _ ≫ Lf'.map (Lg.map x) :=
    (squareCompositeIso eg ef).inv.naturality x
  have h : Lg.map x ≫ adjg.counit.app (Rf'.obj (Lg'.obj K)) = (αg.app (Rf.obj K, Rg.obj o') ≫
      A'.map (𝟙 (Lg.obj (Rf.obj K)) ×ₘ adjg.counit.app o') ≫ ρ'.app (Lg.obj (Rf.obj K))) ≫
        map adjf adjf' eg ef K := by
    rw [← map_unitProjection_comp_counit, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (adjg.counit.naturality _)
  calc _ = Lg'.map (Lf.map x) ≫
        (Lg'.map (Lf.map ((pushforwardSquare adjf adjf' adjg adjg' eg ef).app (Lg'.obj K))) ≫
          Lg'.map (adjf.counit.app _) ≫ adjg'.counit.app (Lg'.obj K)) := by
        simp only [x, Functor.map_comp, Category.assoc]
    _ = _ := by
        rw [hψ, reassoc_of% hx, ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc,
          map_baseChangeMap_comp_counit]
        simp only [Functor.map_comp, Category.assoc]

/-- The adjunct of the left-hand composite of the square, under `Lf ⋙ Lg' ⊣ Rg' ⋙ Rf`. -/
theorem lhs_adjunct (K : T)
    (hsq : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' (Rf.obj K) (Rg.obj o'))
    (hunit : ∀ X : S', αf'.app (X, o') ≫ B'.map (𝟙 (Lf'.obj X) ×ₘ u) ≫ ρ''.app (Lf'.obj X) =
      Lf'.map (ρ'.app X)) :
    Lg'.map (Lf.map (unitProjection adjg A' A αg o' ρ' (Rf.obj K) ≫
        Rg.map (map adjf adjf' eg ef K) ≫
          (pushforwardSquare adjf adjf' adjg adjg' eg ef).app (Lg'.obj K)) ≫
        adjf.counit.app _) ≫ adjg'.counit.app (Lg'.obj K) =
      Lg'.map (αf.app (Rf.obj K, Rg.obj o')) ≫ αg'.app (Lf.obj (Rf.obj K), Lf.obj (Rg.obj o')) ≫
        B'.map (Lg'.map (adjf.counit.app K) ×ₘ
          ((squareCompositeIso eg ef).inv.app (Rg.obj o') ≫ Lf'.map (adjg.counit.app o') ≫ u)) ≫
        ρ''.app (Lg'.obj K) := by
  have hαf' := αf'.naturality (X := (((Lg.obj (Rf.obj K)), Lg.obj (Rg.obj o')) : S' × S'))
    (Y := (((Lg.obj (Rf.obj K)), o') : S' × S')) (𝟙 (Lg.obj (Rf.obj K)) ×ₘ adjg.counit.app o')
  simp only [Functor.comp_map, Functor.prod_map] at hαf'
  have hρ'' := ρ''.naturality
    ((squareCompositeIso eg ef).hom.app (Rf.obj K) ≫ Lg'.map (adjf.counit.app K))
  simp only [Functor.comp_map, Functor.prod'_map, Functor.id_map, Functor.const_obj_map,
    Functor.id_obj, Functor.comp_obj, Functor.prod'_obj, Functor.const_obj_obj] at hρ''
  rw [TensorComparisonCompatible] at hsq
  rw [lhs_adjunct_eq]
  rw [← hunit (Lg.obj (Rf.obj K))]
  simp only [Category.assoc]
  rw [reassoc_of% hαf', ← hρ'']
  have hsplit : B'.map (Lf'.map (𝟙 (Lg.obj (Rf.obj K))) ×ₘ Lf'.map (adjg.counit.app o')) ≫
      B'.map (𝟙 (Lf'.obj (Lg.obj (Rf.obj K))) ×ₘ u) ≫
      B'.map ((squareCompositeIso eg ef).hom.app (Rf.obj K) ≫
        Lg'.map (adjf.counit.app K) ×ₘ 𝟙 o'') =
      B'.map ((squareCompositeIso eg ef).hom.app (Rf.obj K) ×ₘ
        (squareCompositeIso eg ef).hom.app (Rg.obj o')) ≫
      B'.map (Lg'.map (adjf.counit.app K) ×ₘ
        ((squareCompositeIso eg ef).inv.app (Rg.obj o') ≫ Lf'.map (adjg.counit.app o') ≫
          u)) := by
    simp only [← B'.map_comp, prod_comp, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% hsplit, reassoc_of% hsq, Iso.inv_hom_id_app_assoc]

/-- `Lg'` of `τ` followed by the counit is the identification of the two composites around the
square at `Rg 𝟙'`, followed by the counit of `Lg ⊣ Rg` and the unit comparison. -/
private theorem map_transposedUnitBaseChange_comp_counit :
    Lg'.map (transposedUnitBaseChange adjg adjg' eg ef o' o'' u) ≫ adjg'.counit.app o'' =
      (squareCompositeIso eg ef).inv.app (Rg.obj o') ≫ Lf'.map (adjg.counit.app o') ≫ u := by
  rw [transposedUnitBaseChange, Functor.map_comp, Category.assoc, ← Functor.comp_map Rg' Lg',
    adjg'.counit.naturality, Functor.id_map, ← Category.assoc,
    map_baseChangeMap_comp_counit adjg adjg' ef eg o', Category.assoc]
  rfl

/-- The defining equation of `adjunctionTensorMap`, after a morphism out of its target. -/
private theorem map_adjunctionTensorMap_comp_map_comp_counit (K : T) (J : S) {Z : T}
    (f : B.obj (K, Lf.obj J) ⟶ Z) :
    Lf.map (adjunctionTensorMap adjf A B αf K J ≫ Rf.map f) ≫ adjf.counit.app Z =
      αf.app (Rf.obj K, J) ≫ B.map (adjf.counit.app K ×ₘ 𝟙 (Lf.obj J)) ≫ f := by
  rw [Functor.map_comp, Category.assoc, ← Functor.comp_map Rf Lf, adjf.counit.naturality,
    Functor.id_map, ← Category.assoc, map_adjunctionTensorMap_comp_counit, Category.assoc]

/-- The adjunct of the right-hand composite of the square, under `Lf ⋙ Lg' ⊣ Rg' ⋙ Rf`. -/
theorem rhs_adjunct (K : T) :
    Lg'.map (Lf.map (adjunctionTensorMap adjf A B αf K (Rg.obj o') ≫
        Rf.map (B.map (𝟙 K ×ₘ transposedUnitBaseChange adjg adjg' eg ef o' o'' u) ≫
          unitProjection adjg' B' B αg' o'' ρ'' K)) ≫
        adjf.counit.app _) ≫ adjg'.counit.app (Lg'.obj K) =
      Lg'.map (αf.app (Rf.obj K, Rg.obj o')) ≫ αg'.app (Lf.obj (Rf.obj K), Lf.obj (Rg.obj o')) ≫
        B'.map (Lg'.map (adjf.counit.app K) ×ₘ
          ((squareCompositeIso eg ef).inv.app (Rg.obj o') ≫ Lf'.map (adjg.counit.app o') ≫ u)) ≫
        ρ''.app (Lg'.obj K) := by
  have hαg' := αg'.naturality (X := ((Lf.obj (Rf.obj K), Lf.obj (Rg.obj o')) : T × T))
    (Y := ((K, Rg'.obj o'') : T × T))
    (adjf.counit.app K ×ₘ transposedUnitBaseChange adjg adjg' eg ef o' o'' u)
  simp only [Functor.comp_map, Functor.prod_map] at hαg'
  rw [map_adjunctionTensorMap_comp_map_comp_counit]
  simp only [Functor.map_comp, Category.assoc, map_unitProjection_comp_counit]
  have hB : B.map (adjf.counit.app K ×ₘ 𝟙 (Lf.obj (Rg.obj o'))) ≫
      B.map (𝟙 K ×ₘ transposedUnitBaseChange adjg adjg' eg ef o' o'' u) =
      B.map (adjf.counit.app K ×ₘ transposedUnitBaseChange adjg adjg' eg ef o' o'' u) := by
    rw [← bifunctor_map_comp_both]
    congr 2
    · exact Category.comp_id _
    · exact Category.id_comp _
  have hB' : B'.map (Lg'.map (adjf.counit.app K) ×ₘ
      Lg'.map (transposedUnitBaseChange adjg adjg' eg ef o' o'' u)) ≫
      B'.map (𝟙 (Lg'.obj K) ×ₘ adjg'.counit.app o'') =
      B'.map (Lg'.map (adjf.counit.app K) ×ₘ
        (Lg'.map (transposedUnitBaseChange adjg adjg' eg ef o' o'' u) ≫ adjg'.counit.app o'')) := by
    rw [← bifunctor_map_comp_both]
    congr 2
    · exact Category.comp_id _
  rw [← Functor.map_comp_assoc Lg' (B.map _), hB, reassoc_of% hαg', reassoc_of% hB',
    map_transposedUnitBaseChange_comp_counit]

/-- The composite of `Φ`, of `Rg` of the base change map and of `ψ` is the projection formula map of
`Lf ⊣ Rf` at `(K, J)` followed by `τ` in the second factor and by `Φ'`, if the comparisons are
compatible around the square at `(Rf K, J)` and the comparison along `Lf'` is compatible with the
units. -/
theorem unitProjection_comp_map_comp_pushforwardSquare (K : T)
    (hsq : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' (Rf.obj K) (Rg.obj o'))
    (hunit : ∀ X : S', αf'.app (X, o') ≫ B'.map (𝟙 (Lf'.obj X) ×ₘ u) ≫ ρ''.app (Lf'.obj X) =
      Lf'.map (ρ'.app X)) :
    unitProjection adjg A' A αg o' ρ' (Rf.obj K) ≫ Rg.map (map adjf adjf' eg ef K) ≫
        (pushforwardSquare adjf adjf' adjg adjg' eg ef).app (Lg'.obj K) =
      adjunctionTensorMap adjf A B αf K (Rg.obj o') ≫
        Rf.map (B.map (𝟙 K ×ₘ transposedUnitBaseChange adjg adjg' eg ef o' o'' u) ≫
          unitProjection adjg' B' B αg' o'' ρ'' K) :=
  ext_of_comp_counit adjf adjg' _ _ ((lhs_adjunct adjf adjf' adjg adjg' eg ef A A' B B' αf αf'
    αg αg' o' ρ' o'' ρ'' u K hsq hunit).trans
      (rhs_adjunct adjf adjg adjg' eg ef A B B' αf αg' o' o'' ρ'' u K).symm)

end Square

end DCAG.CategoryTheory.BaseChange
