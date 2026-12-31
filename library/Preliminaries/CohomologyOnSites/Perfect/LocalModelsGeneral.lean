/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/LocalModelsGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Perfect.LocalModels
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalLifting
import Preliminaries.Tags.StacksAttribute

/-!
# Strictly perfect models on a covering, at independent site universes

Let `(C, O)` be a ringed site whose underlying category has a final object `T`, and let `E` be an
object of `D(O)`. If there are a covering `{V → T}`, strictly perfect complexes `P_V` of
`O|_V`-modules and isomorphisms `P_V ≅ E|_V` in `D(O|_V)`, then `E` is perfect. This is part (1) of
Stacks 08G6, here with the objects and the morphisms of `C` in independent universes. At the same
generality, a strictly perfect local model of a complex restricts along an arrow of the site, and
every complex representing a perfect object is a perfect complex.

## Main results

* `AlgebraicGeometry.RingedSite.isPerfect_of_forall_coveringFamily_strictlyPerfect_general`: Stacks
  08G6, part (1), with the covering given above every object of the site rather than above a final
  object.
* `AlgebraicGeometry.RingedSite.exists_localModel_restrictComplex_of_hom`: a strictly perfect local
  model of a complex over an object restricts to one over any object mapping to it.
* `AlgebraicGeometry.RingedSite.isPerfectComplex_of_isPerfect`: every complex representing a
  perfect object of `D(O)` is a perfect complex.

## Implementation notes

The sections of the modules lie in the universe of the sections of the structure sheaf: strict
perfectness compares a module with `SheafOfModules.free I` for `I` in the universe of the ring.

## References

* [Stacks Project, Tag 08G6](https://stacks.math.columbia.edu/tag/08G6)
* [Stacks Project, Tag 08FR](https://stacks.math.columbia.edu/tag/08FR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w d

/-- A property that holds on a covering of every member of a covering of `U` holds on a covering of
`U`. -/
theorem CategoryTheory.GrothendieckTopology.exists_presieve_of_forall_exists {C : Type*}
    [Category* C] (J : GrothendieckTopology C) {Q : C → Prop} {U : C} {S : Presieve U}
    (hS : Sieve.generate S ∈ J U)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ T : Presieve V, Sieve.generate T ∈ J V ∧
      ∀ ⦃W : C⦄ (g : W ⟶ V), T g → Q W) :
    ∃ T : Presieve U, Sieve.generate T ∈ J U ∧ ∀ ⦃W : C⦄ (g : W ⟶ U), T g → Q W := by
  refine ⟨fun W _ ↦ Q W, J.transitive hS _ ?_, fun _ _ hW ↦ hW⟩
  rintro Z p ⟨V, a, f, hf, rfl⟩
  obtain ⟨T, hT, hQ⟩ := h f hf
  refine J.superset_covering ?_ (J.pullback_stable a hT)
  rintro Y k ⟨Y', b, g, hg, hbg⟩
  exact ⟨Y', b, g ≫ f, hQ g hg, by rw [← Category.assoc, hbg, Category.assoc]⟩

namespace AlgebraicGeometry.RingedSite

section CoveringFamilies

variable (X : RingedSite.{u, v, w})
variable [HasSheafify X.J AddCommGrpCat.{w}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{w}]
variable [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [HasDerivedCategory.{d}
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O))]
variable [hDer : ∀ V : X.C, HasDerivedCategory.{d}
    (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over V))]

-- Exactness of restriction to a slice, and the derived category of a slice.
attribute [local instance] ovFunctorLimits ovFunctorColimits
  locallyOverRingSheafHasDerivedCategory

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d}
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O))] in
/-- A strictly perfect model of the restriction of a chosen representative `K` of `E` to the slice
over `V`, taken in the derived category, is refined by honest quasi-isomorphisms over the members
of a covering sieve of `V`. -/
private theorem exists_coveringSieve_quasiIso_models_general (V : X.C)
    (K : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)) ℤ)
    {P : CochainComplex
      (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over V)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over V) P)
    (α : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj (X.restrictComplex K V)) :
    ∃ S' : Sieve V, S' ∈ X.J V ∧
      ∀ ⦃W : X.C⦄ (g : W ⟶ V), S' g →
        ∃ Q' : CochainComplex
            (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over W)) ℤ,
          IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over W) Q' ∧
            ∃ q : Q' ⟶ X.restrictComplex K W, QuasiIso q := by
  obtain ⟨S', hS', hquasi⟩ := SheafOfModules.exists_coveringSieve_quasiIso hP α
  refine ⟨S', hS', fun W g hg => ?_⟩
  obtain ⟨β, hβ⟩ := hquasi g hg
  let c := (DCAG.SheafOfModules.overFunctorMapComplexIso
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O) g).app K
  refine ⟨_, SheafOfModules.isStrictlyPerfect_overMap
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O) g hP,
    β ≫ c.hom, inferInstance⟩

/-- **Strictly perfect models on a covering of every object make an object of `D(O)` perfect.**
Let `E` be an object of `D(O)` and suppose that every object `U` of `C` admits a covering `{V → U}`
over each member of which there are a strictly perfect complex `P_V` of `O|_V`-modules and an
isomorphism `P_V ≅ E|_V` in `D(O|_V)`. Then `E` is perfect. -/
theorem isPerfect_of_forall_coveringFamily_strictlyPerfect_general
    (E : DerivedCategory
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)))
    (h : ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧
      ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
        ∃ P : CochainComplex
            (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over V)) ℤ,
          IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over V) P ∧
            Nonempty (DerivedCategory.Q.obj P ≅
              (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)
                V).mapDerivedCategory.obj E)) :
    X.IsPerfect E := by
  classical
  obtain ⟨K, eK⟩ : Σ' K : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)) ℤ,
      DerivedCategory.Q.obj K ≅ E :=
    ⟨DerivedCategory.Q.objPreimage E, DerivedCategory.Q.objObjPreimageIso E⟩
  have hrepr : ∀ V : X.C, DerivedCategory.Q.obj (X.restrictComplex K V) ≅
      (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)
        V).mapDerivedCategory.obj E := fun V =>
    ((SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)
      V).mapDerivedCategoryFactors.app K).symm ≪≫
      (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)
        V).mapDerivedCategory.mapIso eK
  refine ⟨K, fun U => ?_, ⟨eK⟩⟩
  obtain ⟨S, hS, hmodels⟩ := h U
  refine X.J.exists_presieve_of_forall_exists hS fun V f hf ↦ ?_
  obtain ⟨P, hP, ⟨α⟩⟩ := hmodels f hf
  obtain ⟨S', hS', hm⟩ :=
    exists_coveringSieve_quasiIso_models_general X V K hP (α ≪≫ (hrepr V).symm)
  exact ⟨S'.arrows, by rwa [Sieve.generate_sieve], hm⟩

end CoveringFamilies

section ChosenRepresentative

attribute [local instance] DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits

variable (X : RingedSite.{u, v, w})
variable [HasSheafify X.J AddCommGrpCat.{w}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{w}]
variable [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasDerivedCategory.{d} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
variable [hDer : ∀ V : X.C,
  HasDerivedCategory.{d} (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V))]

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
  hDer in
/-- **A strictly perfect local model restricts along an arrow of the site.**  If over `V` a
strictly perfect complex maps quasi-isomorphically to the restriction of `K`, then so does its
restriction over any `W` mapping to `V`. -/
theorem exists_localModel_restrictComplex_of_hom
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    {V W : X.C} (g : W ⟶ V)
    (h : ∃ P : CochainComplex
        (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) ℤ,
      IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) P ∧
        ∃ q : P ⟶ X.restrictComplex K V, QuasiIso q) :
    ∃ P : CochainComplex
        (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)) ℤ,
      IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W) P ∧
        ∃ q : P ⟶ X.restrictComplex K W, QuasiIso q := by
  obtain ⟨P, hP, q, hq⟩ := h
  let G := SheafOfModules.overMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g
  have : PreservesFiniteLimits G :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits g
  have : PreservesFiniteColimits G :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g
  have : G.Additive := ⟨by intros; ext; rfl⟩
  have : G.PreservesHomology := Functor.preservesHomologyOfExact G
  let c := (DCAG.SheafOfModules.overFunctorMapComplexIso
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g).app K
  refine ⟨_, SheafOfModules.isStrictlyPerfect_overMap
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g hP,
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map q ≫ c.hom, ?_⟩
  have : IsIso c.hom := c.isIso_hom
  infer_instance

/-- **Every complex representing a perfect object of `D(O)` is a perfect complex.** -/
theorem isPerfectComplex_of_isPerfect
    {E : DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (hE : X.IsPerfect E)
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (eK : DerivedCategory.Q.obj K ≅ E) :
    X.IsPerfectComplex K := by
  classical
  obtain ⟨N, hN, ⟨eN⟩⟩ := hE
  have hrepr : ∀ V : X.C, DerivedCategory.Q.obj (X.restrictComplex N V) ≅
      DerivedCategory.Q.obj (X.restrictComplex K V) := fun V =>
    ((SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      V).mapDerivedCategoryFactors.app N).symm ≪≫
      (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        V).mapDerivedCategory.mapIso (eN ≪≫ eK.symm) ≪≫
      (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        V).mapDerivedCategoryFactors.app K
  intro U
  obtain ⟨S, hS, hmodels⟩ := hN U
  refine X.J.exists_presieve_of_forall_exists hS fun V f hf ↦ ?_
  obtain ⟨P, hP, q, hq⟩ := hmodels f hf
  have : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  obtain ⟨S', hS', hm⟩ := exists_coveringSieve_quasiIso_models_general X V K hP
    (asIso (DerivedCategory.Q.map q) ≪≫ hrepr V)
  exact ⟨S'.arrows, by rwa [Sieve.generate_sieve], hm⟩

end ChosenRepresentative

end AlgebraicGeometry.RingedSite

end
