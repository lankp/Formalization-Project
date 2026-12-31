/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocalRepresentationOnTheSlices.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; proofs without iterated slices,
from one lemma; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalLifting
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice

/-!
# Local representatives of a morphism of the derived category

Let `(C, O)` be a ringed site, let `E` and `F` be complexes of `O`-modules and `α : E ⟶ F` a
morphism of `D(O)`. Suppose that `E|_V` is strictly perfect. Then `V` has a covering by objects `W`
such that `α|_W` is given by a morphism of complexes `β : E|_W ⟶ F|_W`. For a morphism `W' ⟶ W` the
restriction of `β` gives `α|_{W'}`.

## Main definitions

* `AlgebraicGeometry.RingedSite.restrictComplexMapAlong`: the restriction of `E|_V ⟶ F|_V` along a
  morphism `W ⟶ V`.

## Main results

* `AlgebraicGeometry.RingedSite.exists_coveringSieve_restrictComplexMap`: the representatives.
* `AlgebraicGeometry.RingedSite.mapDerivedCategory_map_eq_restrictComplexMapAlong`: their
  restrictions.

## References

* [Stacks Project, Tag 08FR](https://stacks.math.columbia.edu/tag/08FR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules (overFunctorMapComplexIso)
open DCAG.SheafOfModules.LocalCokernel
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ W : X.C, HasSheafify (X.J.over W) AddCommGrpCat.{w}]
  [∀ W : X.C, (X.J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
  {V W : X.C} {E F : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ}

attribute [local instance] overFunctor_preservesFiniteLimits overFunctor_preservesFiniteColimits
  overMap_preservesFiniteLimits overMap_preservesFiniteColimits

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ W : X.C, HasSheafify (X.J.over W) AddCommGrpCat.{w}]
  [∀ W : X.C, (X.J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A morphism between the restrictions of `E|_V` and `F|_V` along `g : W ⟶ V`, as a morphism
`E|_W ⟶ F|_W`. -/
def ofOverMap (g : W ⟶ V)
    (β : ((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (X.restrictComplex E V) ⟶
      ((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (X.restrictComplex F V)) :
    X.restrictComplex E W ⟶ X.restrictComplex F W :=
  (overFunctorMapComplexIso.{w} (ringSheaf X.O) g).inv.app E ≫ β ≫
    (overFunctorMapComplexIso.{w} (ringSheaf X.O) g).hom.app F

/-- The restriction of a morphism `β : E|_V ⟶ F|_V` along `g : W ⟶ V`. -/
def restrictComplexMapAlong (g : W ⟶ V) (β : X.restrictComplex E V ⟶ X.restrictComplex F V) :
    X.restrictComplex E W ⟶ X.restrictComplex F W :=
  X.ofOverMap g (((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex
    (ComplexShape.up ℤ)).map β)

/-- The restriction of complexes to the slice over an object. -/
local notation:max "ρ" U:max =>
  Functor.mapHomologicalComplex (SheafOfModules.overFunctor (ringSheaf X.O) U) (ComplexShape.up ℤ)

variable [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]
  [∀ W : X.C, HasDerivedCategory.{d} (SheafOfModules.{w} ((ringSheaf X.O).over W))]

/-- Let `α = Q(s)⁻¹ ∘ Q(b)` with a quasi-isomorphism `s : F ⟶ Z`. A morphism `β` between the
restrictions of `E|_V` and `F|_V` along `g : W ⟶ V` gives `α|_W` if `s ∘ β` and `b` have the same
restriction in the derived category. -/
theorem mapDerivedCategory_map_eq_ofOverMap (g : W ⟶ V)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F)
    {Z : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ} (b : E ⟶ Z) (s : F ⟶ Z)
    (hs : IsIso (DerivedCategory.Q.map s))
    (hα : α = DerivedCategory.Q.map b ≫ inv (DerivedCategory.Q.map s))
    (β : ((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (X.restrictComplex E V) ⟶
      ((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (X.restrictComplex F V))
    (hβ : DerivedCategory.Q.map (β ≫ ((SheafOfModules.overMap.{w} (ringSheaf X.O)
        g).mapHomologicalComplex (ComplexShape.up ℤ)).map ((ρ V).map s)) =
      DerivedCategory.Q.map (((SheafOfModules.overMap.{w} (ringSheaf X.O)
        g).mapHomologicalComplex (ComplexShape.up ℤ)).map ((ρ V).map b))) :
    (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategory.map α ≫
        (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategoryFactors.hom.app F =
      (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategoryFactors.hom.app E ≫
        DerivedCategory.Q.map (X.ofOverMap g β) := by
  let ψ := overFunctorMapComplexIso.{w} (ringSheaf X.O) g
  refine Functor.mapDerivedCategory_map_eq_of_Q_eq _ α b s hs hα _ ?_
  have h₁ : X.ofOverMap g β ≫ (ρ W).map s = ψ.inv.app E ≫
      (β ≫ ((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ((ρ V).map s)) ≫ ψ.hom.app Z := by
    simp only [ofOverMap, Category.assoc]
    exact congrArg (fun k ↦ ψ.inv.app E ≫ β ≫ k) (ψ.hom.naturality s).symm
  have h₂ : ψ.inv.app E ≫ ((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ((ρ V).map b) ≫ ψ.hom.app Z =
        (ρ W).map b := NatIso.naturality_1 ψ b
  exact (congrArg DerivedCategory.Q.map h₁).trans <| by
    rw [Functor.map_comp, Functor.map_comp, hβ, ← Functor.map_comp, ← Functor.map_comp, h₂]

/-- **Tag 08FR, part (1),** for complexes on `C`. Let `E|_V` be strictly perfect. On a covering of
`V` by objects `W`, the restriction `α|_W` of a morphism `α : E ⟶ F` of `D(O)` is given by a
morphism of complexes `E|_W ⟶ F|_W`. -/
theorem exists_coveringSieve_restrictComplexMap
    (hE : IsStrictlyPerfect ((ringSheaf X.O).over V) (X.restrictComplex E V))
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) :
    ∃ S : Sieve V, S ∈ X.J V ∧ ∀ ⦃W : X.C⦄ (g : W ⟶ V), S g →
      ∃ β : X.restrictComplex E W ⟶ X.restrictComplex F W,
        (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategory.map α ≫
            (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategoryFactors.hom.app F =
          (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategoryFactors.hom.app E ≫
            DerivedCategory.Q.map β := by
  obtain ⟨a, _, ha⟩ := hE.exists_isZero_X
  obtain ⟨Z, b, s, hs, hα⟩ := DerivedCategory.left_fac α
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hs
  obtain ⟨S, hS, h⟩ := SheafOfModules.exists_coveringSieve_lift_homotopy hE a
    (fun i hi ↦ ha i (Or.inl hi)) ((ρ V).map s)
    (CochainComplex.isApproximation_of_quasiIso _ a) ((ρ V).map b)
  refine ⟨S, hS, fun W g hg ↦ ?_⟩
  obtain ⟨β, ⟨H⟩⟩ := h g hg
  exact ⟨_, X.mapDerivedCategory_map_eq_ofOverMap g α b s hs hα β
    (DerivedCategory.Q_map_eq_of_homotopy _ H)⟩

/-- If a morphism of complexes `β : E|_V ⟶ F|_V` gives `α|_V`, then its restriction along
`g : W ⟶ V` gives `α|_W`. -/
theorem mapDerivedCategory_map_eq_restrictComplexMapAlong (g : W ⟶ V)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F)
    (β : X.restrictComplex E V ⟶ X.restrictComplex F V)
    (hβ : (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategory.map α ≫
        (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategoryFactors.hom.app F =
      (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategoryFactors.hom.app E ≫
        DerivedCategory.Q.map β) :
    (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategory.map α ≫
        (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategoryFactors.hom.app F =
      (SheafOfModules.overFunctor.{w} (ringSheaf X.O) W).mapDerivedCategoryFactors.hom.app E ≫
        DerivedCategory.Q.map (X.restrictComplexMapAlong g β) := by
  obtain ⟨Z, b, s, hs, hα⟩ := DerivedCategory.left_fac α
  refine X.mapDerivedCategory_map_eq_ofOverMap g α b s hs hα _ ?_
  rw [← Functor.map_comp]
  exact Functor.Q_map_mapHomologicalComplex_eq_of_Q_map_eq (SheafOfModules.overMap.{w} _ g)
    (Functor.Q_map_eq_of_mapDerivedCategory_map_eq _ α b s hs hα β hβ)

end AlgebraicGeometry.RingedSite

end
