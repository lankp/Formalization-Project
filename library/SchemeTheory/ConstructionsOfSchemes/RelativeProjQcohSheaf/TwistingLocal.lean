/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/TwistingLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadruplePullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Union
public import SchemeTheory.Descent.QuasiCoherent.Zariski

/-!
# The conditions on the map `ψ` of a quadruple are local

Let `f : T ⟶ S` be a morphism of schemes, `𝒜` a graded `𝒪_S`-algebra, `d` an integer and `L` an
invertible `𝒪_T`-module. A family of morphisms `ψ_n : f^*𝒜_{nd} ⟶ L^{⊗ n}` is a homomorphism of
graded algebras if it is multiplicative and unital. Both conditions can be checked on an open cover
of `T`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.pullbackFamily`: the pullback
  `(g ≫ f)^*𝒜_{nd} ⟶ (g^*L)^{⊗ n}` of such a family along `g : T' ⟶ T`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.pullbackFamily_mul_iff`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.pullbackFamily_one_iff`: the pullback of a family is
  multiplicative, or unital, if and only if the inverse image of the corresponding equation holds.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.mul_of_pullbackFamily_mul_cover`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.one_of_pullbackFamily_one_cover`: a family is
  multiplicative, or unital, if its pullbacks to the members of an open cover are.

## References

* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence

universe v u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T' T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The pullback along `g : T' ⟶ T` of a family of morphisms `f^*𝒜_{nd} ⟶ L^{⊗ n}`: the morphisms
`(g ≫ f)^*𝒜_{nd} ≅ g^*f^*𝒜_{nd} ⟶ g^*(L^{⊗ n}) ≅ (g^*L)^{⊗ n}`. -/
def pullbackFamily
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (g : T' ⟶ T) (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom (g ≫ f))).obj (A.piece (i * d)) ⟶
      (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece i :=
  compComparison g f (A.piece (i * d)) ≫
    (pullbackFunctor (ringedSpaceHom g)).map (app i) ≫ laurentPullback g L i

/-- The isomorphism `(g ≫ f)^*𝒜_{id} ⊗ (g ≫ f)^*𝒜_{jd} ≅ g^*(f^*𝒜_{id} ⊗ f^*𝒜_{jd})`. -/
def pullbackMulConj (g : T' ⟶ T) (i j : ℤ) :
    MonoidalCategoryStruct.tensorObj
        ((pullbackFunctor (ringedSpaceHom (g ≫ f))).obj (A.piece (i * d)))
        ((pullbackFunctor (ringedSpaceHom (g ≫ f))).obj (A.piece (j * d))) ⟶
      (pullbackFunctor (ringedSpaceHom g)).obj
        (MonoidalCategoryStruct.tensorObj
          ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)))
          ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (j * d)))) :=
  MonoidalCategoryStruct.tensorHom (compComparison g f (A.piece (i * d)))
      (compComparison g f (A.piece (j * d))) ≫
    inv (pullbackTensorComparison (ringedSpaceHom g)
      ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)))
      ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (j * d))))

/-- The morphism `pullbackMulConj g i j` is an isomorphism. -/
instance isIso_pullbackMulConj (g : T' ⟶ T) (i j : ℤ) :
    IsIso (pullbackMulConj (f := f) (A := A) (d := d) g i j) := by
  rw [pullbackMulConj]
  infer_instance

/-- Taking the tensor product of two components and multiplying in `⨁ L^{⊗ n}` commutes with
pullback along `g`. -/
theorem pullbackMulConj_lhs
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (g : T' ⟶ T) (i j : ℤ) :
    MonoidalCategoryStruct.tensorHom (pullbackFamily app g i) (pullbackFamily app g j) ≫
        (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).mulSheaf i j =
      pullbackMulConj g i j ≫
        (pullbackFunctor (ringedSpaceHom g)).map
          (MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ (laurent L).mulSheaf i j) ≫
        laurentPullback g L (i + j) := by
  have core : pullbackTensorComparison (ringedSpaceHom g)
        ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)))
        ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (j * d))) ≫
      (MonoidalCategoryStruct.tensorHom ((pullbackFunctor (ringedSpaceHom g)).map (app i))
          ((pullbackFunctor (ringedSpaceHom g)).map (app j)) ≫
        MonoidalCategoryStruct.tensorHom (laurentPullback g L i) (laurentPullback g L j) ≫
          laurentMul ((pullbackFunctor (ringedSpaceHom g)).obj L) i j) =
      (pullbackFunctor (ringedSpaceHom g)).map
          (MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ laurentMul L i j) ≫
        laurentPullback g L (i + j) := by
    rw [← Category.assoc, ← pullbackTensorComparison_naturality_tensorHom (ringedSpaceHom g)
      (app i) (app j), Category.assoc, laurentPullback_mul g L i j,
      CategoryTheory.Functor.map_comp, Category.assoc]
  rw [laurent_mulSheaf_eq, laurent_mulSheaf_eq, pullbackMulConj, pullbackFamily, pullbackFamily,
    ← MonoidalCategory.tensorHom_comp_tensorHom, ← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [(IsIso.inv_comp_eq _).mpr core.symm]

/-- Multiplying in `𝒜` and applying the component of degree `i + j` commutes with pullback along
`g`. -/
theorem pullbackMulConj_rhs
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (g : T' ⟶ T) (i j : ℤ) :
    inv (pullbackTensorComparison (ringedSpaceHom (g ≫ f)) (A.piece (i * d))
          (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom (g ≫ f))).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        pullbackFamily app g (i + j) =
      pullbackMulConj g i j ≫
        (pullbackFunctor (ringedSpaceHom g)).map
          (inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d))
                (A.piece (j * d))) ≫
            (pullbackFunctor (ringedSpaceHom f)).map
              (A.mulSheaf (i * d) (j * d) ≫
                eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
            app (i + j)) ≫
        laurentPullback g L (i + j) := by
  rw [pullbackMulConj, pullbackFamily]
  exact inv_pullbackTensorComparison_comp_map_comp_compComparison g f
    (A.mulSheaf (i * d) (j * d) ≫
      eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d)))
    (app (i + j)) (laurentPullback g L (i + j))

/-- The pullback of a family along `g` is multiplicative in degrees `i` and `j` if and only if the
inverse image along `g` of the equation for the family holds. -/
theorem pullbackFamily_mul_iff
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (g : T' ⟶ T) (i j : ℤ) :
    (MonoidalCategoryStruct.tensorHom (pullbackFamily app g i) (pullbackFamily app g j) ≫
          (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).mulSheaf i j =
        inv (pullbackTensorComparison (ringedSpaceHom (g ≫ f)) (A.piece (i * d))
              (A.piece (j * d))) ≫
          (pullbackFunctor (ringedSpaceHom (g ≫ f))).map
            (A.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
          pullbackFamily app g (i + j)) ↔
      (pullbackFunctor (ringedSpaceHom g)).map
          (MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ (laurent L).mulSheaf i j) =
        (pullbackFunctor (ringedSpaceHom g)).map
          (inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d))
                (A.piece (j * d))) ≫
            (pullbackFunctor (ringedSpaceHom f)).map
              (A.mulSheaf (i * d) (j * d) ≫
                eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
            app (i + j)) := by
  rw [pullbackMulConj_lhs app g i j, pullbackMulConj_rhs app g i j,
    cancel_epi (pullbackMulConj (f := f) (A := A) (d := d) g i j),
    cancel_mono (laurentPullback g L (i + j))]

/-- A family is multiplicative in degrees `i` and `j` if the inverse images of this equation to the
members of an open cover hold. -/
theorem mul_of_pullback_map_cover
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    {I : Type v} {X : I → Scheme.{u}} (g : ∀ k, X k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤) (i j : ℤ)
    (h : ∀ k : I, (pullbackFunctor (ringedSpaceHom (g k))).map
          (MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ (laurent L).mulSheaf i j) =
        (pullbackFunctor (ringedSpaceHom (g k))).map
          (inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d))
                (A.piece (j * d))) ≫
            (pullbackFunctor (ringedSpaceHom f)).map
              (A.mulSheaf (i * d) (j * d) ≫
                eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
            app (i + j))) :
    MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ (laurent L).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        app (i + j) :=
  DCAG.Descent.hom_ext_of_pullback_map_eq g hg h

/-- A family is multiplicative in degrees `i` and `j` if its pullbacks to the members of an open
cover are. -/
theorem mul_of_pullbackFamily_mul_cover
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    {I : Type v} {X : I → Scheme.{u}} (g : ∀ k, X k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤) (i j : ℤ)
    (h : ∀ k : I,
      MonoidalCategoryStruct.tensorHom (pullbackFamily app (g k) i)
            (pullbackFamily app (g k) j) ≫
          (laurent ((pullbackFunctor (ringedSpaceHom (g k))).obj L)).mulSheaf i j =
        inv (pullbackTensorComparison (ringedSpaceHom (g k ≫ f)) (A.piece (i * d))
              (A.piece (j * d))) ≫
          (pullbackFunctor (ringedSpaceHom (g k ≫ f))).map
            (A.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
          pullbackFamily app (g k) (i + j)) :
    MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ (laurent L).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        app (i + j) :=
  mul_of_pullback_map_cover app g hg i j fun k ↦
    (pullbackFamily_mul_iff app (g k) i j).mp (h k)

/-- A family is unital if the inverse images of this equation to the members of an open cover
hold. -/
theorem one_of_pullback_map_cover
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    {I : Type v} {X : I → Scheme.{u}} (g : ∀ k, X k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤)
    (h : ∀ k : I, (pullbackFunctor (ringedSpaceHom (g k))).map
          (DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
            (pullbackFunctor (ringedSpaceHom f)).map
              (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
            app 0) =
        (pullbackFunctor (ringedSpaceHom (g k))).map
          (SheafOfModules.GradedAlgebra.oneHom (laurent L))) :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
        app 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent L) :=
  DCAG.Descent.hom_ext_of_pullback_map_eq g hg h

/-! ### The unit -/

/-- Let `u`, `α`, `β` and `l` be isomorphisms with `u ≫ a = α ≫ (β ≫ n) ≫ l` and
`u ≫ b = α ≫ (β ≫ i) ≫ l`. Then `a = b` if and only if `n = i`. -/
private theorem eq_iff_of_unitConj {C : Type*} [Category C] {X Y Z Z' W W' : C}
    (α : X ⟶ Y) (β : Y ⟶ Z) (l : Z' ⟶ W') (u : X ⟶ W)
    (hα : IsIso α) (hβ : IsIso β) (hl : IsIso l) (hu : IsIso u)
    (n i : Z ⟶ Z') (a b : W ⟶ W')
    (ha : u ≫ a = α ≫ (β ≫ n) ≫ l) (hb : u ≫ b = α ≫ (β ≫ i) ≫ l) :
    a = b ↔ n = i := by
  have := hα
  have := hβ
  have := hl
  have := hu
  rw [← cancel_epi u, ha, hb, cancel_epi α, cancel_mono l, cancel_epi β]

/-- If `n ≫ l = γ ≫ b` and `α ≫ β ≫ γ = u`, then `u ≫ b = α ≫ (β ≫ n) ≫ l`. -/
private theorem unitConj_of_comp_eq {C : Type*} [Category C] {X Y Z Z' W W' : C}
    (α : X ⟶ Y) (β : Y ⟶ Z) (γ : Z ⟶ W) (n : Z ⟶ Z') (l : Z' ⟶ W') (u : X ⟶ W) (b : W ⟶ W')
    (hnl : n ≫ l = γ ≫ b) (hu : α ≫ β ≫ γ = u) :
    u ≫ b = α ≫ (β ≫ n) ≫ l := by
  rw [← hu, Category.assoc, Category.assoc, Category.assoc, hnl]

/-- The inverse image of the unit `𝒪_S ⟶ 𝒜₀` followed by the component of degree zero is
`f^*𝒪_S ≅ 𝒪_T` followed by the unit of `f^*𝒜` and this component. -/
theorem map_oneHom_comp_family_zero
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i) :
    (pullbackFunctor (ringedSpaceHom f)).map
          (SheafOfModules.GradedAlgebra.oneHom A ≫
            eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ app 0 =
      pullbackUnitComparison (ringedSpaceHom f) ≫
        DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
          (pullbackFunctor (ringedSpaceHom f)).map
            (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ app 0 :=
  (congrArg (fun z ↦ z ≫ app 0)
      (CategoryTheory.Functor.map_comp (pullbackFunctor (ringedSpaceHom f))
        (SheafOfModules.GradedAlgebra.oneHom A)
        (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))))).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ z ≫ ((pullbackFunctor (ringedSpaceHom f)).map
            (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ app 0))
          (DCAG.PullbackStrictUnit.pullbackUnitComparison_comp_pullbackOne
            (ringedSpaceHom f) A).symm).trans
        (Category.assoc _ _ _)))

/-- Applying the component of degree zero to the unit of `f^*𝒜` commutes with pullback along `g`. -/
theorem pullbackUnitComparison_comp_family_one
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (g : T' ⟶ T) :
    pullbackUnitComparison (ringedSpaceHom (g ≫ f)) ≫
        DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom (g ≫ f)) A ≫
          (pullbackFunctor (ringedSpaceHom (g ≫ f))).map
            (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
          pullbackFamily app g 0 =
      compComparison g f (𝟙_ (SheafOfModules.{u} (structureRingSheaf S.toRingedSpace))) ≫
        ((pullbackFunctor (ringedSpaceHom g)).map
              (pullbackUnitComparison (ringedSpaceHom f)) ≫
            (pullbackFunctor (ringedSpaceHom g)).map
              (DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
                (pullbackFunctor (ringedSpaceHom f)).map
                  (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ app 0)) ≫
          laurentPullback g L 0 := by
  rw [← map_oneHom_comp_family_zero (pullbackFamily app g), pullbackFamily, ← Category.assoc,
    ← compComparison_naturality, Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
    map_oneHom_comp_family_zero app, Functor.map_comp, Category.assoc]

/-- The unit of `⨁ L^{⊗ n}` commutes with pullback along `g`. -/
theorem pullbackUnitComparison_comp_oneHom_laurent_pullback (g : T' ⟶ T) :
    pullbackUnitComparison (ringedSpaceHom (g ≫ f)) ≫
        SheafOfModules.GradedAlgebra.oneHom
          (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)) =
      compComparison g f (𝟙_ (SheafOfModules.{u} (structureRingSheaf S.toRingedSpace))) ≫
        ((pullbackFunctor (ringedSpaceHom g)).map
              (pullbackUnitComparison (ringedSpaceHom f)) ≫
            (pullbackFunctor (ringedSpaceHom g)).map
              (SheafOfModules.GradedAlgebra.oneHom (laurent L))) ≫
          laurentPullback g L 0 :=
  unitConj_of_comp_eq
    (compComparison g f (𝟙_ (SheafOfModules.{u} (structureRingSheaf S.toRingedSpace))))
    ((pullbackFunctor (ringedSpaceHom g)).map (pullbackUnitComparison (ringedSpaceHom f)))
    (pullbackUnitComparison (ringedSpaceHom g))
    ((pullbackFunctor (ringedSpaceHom g)).map
      (SheafOfModules.GradedAlgebra.oneHom (laurent L)))
    (laurentPullback g L 0) (pullbackUnitComparison (ringedSpaceHom (g ≫ f)))
    (SheafOfModules.GradedAlgebra.oneHom
      (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)))
    (((congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom g)).map z ≫
              laurentPullback g L 0) (oneHom_laurent L)).trans
          ((congrArg (fun z ↦ z ≫ laurentPullback g L 0)
                (CategoryTheory.Functor.map_id (pullbackFunctor (ringedSpaceHom g))
                  (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))))).trans
            ((Category.id_comp (laurentPullback g L 0)).trans
              (laurentPullback_zero g L)))).trans
      ((Category.comp_id (pullbackUnitComparison (ringedSpaceHom g))).symm.trans
        (congrArg (fun z ↦ pullbackUnitComparison (ringedSpaceHom g) ≫ z)
          (oneHom_laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).symm)))
    (compComparison_unit g f)

/-- The pullback of a family along `g` is unital if and only if the inverse image along `g` of the
equation for the family holds. -/
theorem pullbackFamily_one_iff
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (g : T' ⟶ T) :
    (DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom (g ≫ f)) A ≫
          (pullbackFunctor (ringedSpaceHom (g ≫ f))).map
            (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
          pullbackFamily app g 0 =
        SheafOfModules.GradedAlgebra.oneHom
          (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L))) ↔
      (pullbackFunctor (ringedSpaceHom g)).map
          (DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
            (pullbackFunctor (ringedSpaceHom f)).map
              (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ app 0) =
        (pullbackFunctor (ringedSpaceHom g)).map
          (SheafOfModules.GradedAlgebra.oneHom (laurent L)) :=
  eq_iff_of_unitConj
    (compComparison g f (𝟙_ (SheafOfModules.{u} (structureRingSheaf S.toRingedSpace))))
    ((pullbackFunctor (ringedSpaceHom g)).map (pullbackUnitComparison (ringedSpaceHom f)))
    (laurentPullback g L 0) (pullbackUnitComparison (ringedSpaceHom (g ≫ f)))
    (isIso_compComparison g f _) inferInstance (isIso_laurentPullback g L 0) inferInstance
    _ _ _ _
    (pullbackUnitComparison_comp_family_one app g)
    (pullbackUnitComparison_comp_oneHom_laurent_pullback g)

/-- A family is unital if its pullbacks to the members of an open cover are. -/
theorem one_of_pullbackFamily_one_cover
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    {I : Type v} {X : I → Scheme.{u}} (g : ∀ k, X k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤)
    (h : ∀ k : I,
      DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom (g k ≫ f)) A ≫
          (pullbackFunctor (ringedSpaceHom (g k ≫ f))).map
            (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
          pullbackFamily app (g k) 0 =
        SheafOfModules.GradedAlgebra.oneHom
          (laurent ((pullbackFunctor (ringedSpaceHom (g k))).obj L))) :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
        app 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent L) :=
  one_of_pullback_map_cover app g hg fun k ↦ (pullbackFamily_one_iff app (g k)).mp (h k)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
