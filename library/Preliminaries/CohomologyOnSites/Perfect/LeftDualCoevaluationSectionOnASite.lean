/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/LeftDualCoevaluationSectionOnASite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CurryingHomEquiv
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.CohomologyOnSites.Perfect.LeftDualCoevaluation
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalRepresentatives
public import Preliminaries.CohomologyOnSites.TensorComplex.LocalPureTensorSections
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections
public import Preliminaries.ModulesOnSites.UnitComplexMapsOverAnObject

/-!
# The coevaluation of a left dual as a local section, on a ringed site

Let `(C, O)` be a ringed site, let `M^•` and `N^•` be K-flat complexes of `O`-modules and let `η : 𝟙
⟶ Q(M^•) ⊗^L Q(N^•)` be a morphism of `D(O)` out of the monoidal unit, for instance the coevaluation
of an exact pairing. Every object `V` of `C` has a covering sieve such that, along each of its
arrows `f : W ⟶ V`, the morphism `η` is given by a cocycle `η(1)` of degree zero of `Tot(M^• ⊗_O
N^•)` over `W`.

On a further covering `η(1)` is a finite sum `∑ᵢ fᵢ ⊗ gᵢ` of tensor products of sections of the
terms of `M^•` and `N^•`, by `AlgebraicGeometry.RingedSite.exists_sieve_sum_tensorComplexSection`.

## Main results

* `AlgebraicGeometry.RingedSite.exists_coveringSieve_cocycleHomOver`: a morphism of `D(O)` out of
  the structure sheaf in degree zero is, along the arrows of a covering sieve, induced by a
  degree-zero cocycle section.
* `AlgebraicGeometry.RingedSite.exists_coveringSieve_coevaluationSection`: the same for `η`.
* `AlgebraicGeometry.RingedSite.cocycleOfOver_restrictComplexMapAlong`: the degree-zero cocycle
  section of a morphism of complexes restricts along an arrow of the site.

## Implementation notes

The slice `C/W` has the terminal object `Over.mk (𝟙 W)`, so a morphism of complexes `O|_W[0] ⟶ A|_W`
is given by the image of `1` there, a cocycle of degree zero of `A` over `W`
(`Preliminaries.ModulesOnSites.UnitComplexMapsOverAnObject`). `C` need not have a terminal object.

The two coverings are composed as follows. Along an arrow `g : W' ⟶ W` the morphism of complexes
restricts, by `AlgebraicGeometry.RingedSite.mapDerivedCategory_map_eq_restrictComplexMapAlong`, and
its cocycle becomes the restriction of `η(1)` along `g`, which is the one that is a sum of tensor
products.

## References

* [Stacks Project, Tag 0FPV](https://stacks.math.columbia.edu/tag/0FPV)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0FPQ](https://stacks.math.columbia.edu/tag/0FPQ)
* [Stacks Project, Tag 08FR](https://stacks.math.columbia.edu/tag/08FR)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

universe u d

namespace AlgebraicGeometry.RingedSite

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable (X : RingedSite.{u, u, u})
variable [∀ W : X.C, HasSheafify (X.J.over W) AddCommGrpCat.{u}]
variable [∀ W : X.C, (X.J.over W).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **The degree-zero cocycle section of a chain-level representative restricts along an arrow
of the site.** Let `β : O|_V[0] ⟶ F|_V` be a morphism of complexes out of the restriction of the
structure sheaf in degree zero and let `g : W ⟶ V` be any arrow of `C`. The degree-zero cocycle
section that
`AlgebraicGeometry.RingedSite.restrictComplexMapAlong`, the restriction of `β` along `g`,
corresponds to is the restriction along `g` of the one `β` corresponds to.

This is what composes the two coverings of the proof of [Stacks, Tag 0FPV]: the derived half of
the restriction is
`AlgebraicGeometry.RingedSite.mapDerivedCategory_map_eq_restrictComplexMapAlong`, and this is
its section half, so that the cocycle statement obtained over `W` can be refined to a further
covering *with its section restricted* — which is the form in which the section is known to be a
finite sum of pure tensors.

The proof is naturality of `β` in degree zero along
`Over.homMk g : Over.mk (𝟙 W ≫ g) ⟶ Over.mk (𝟙 V)` in `C/V` together with
`PresheafOfModules.unit_map_one`. Everything else is definitional: the components of
`SheafOfModules.overFunctorMap` and of `SheafOfModules.overFunctorUnitIso` are the identity on
sections, the comparisons `HomologicalComplex.singleObjXSelf` and
`HomologicalComplex.singleMapHomologicalComplex` are `eqToHom`s between definitionally equal
objects, and restriction to a slice reindexes sections along `Over.forget`. -/
theorem cocycleOfOver_restrictComplexMapAlong {V W : X.C} (g : W ⟶ V)
    {F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (β : X.restrictComplex (structureSheafComplex X) V ⟶ X.restrictComplex F V) :
    SheafOfModules.cocycleOfOver (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        ((SheafOfModules.overFunctorUnitComplexIso
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).inv ≫
          restrictComplexMapAlong X g β) =
      (F.X 0).val.map g.op
        (SheafOfModules.cocycleOfOver (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
          ((SheafOfModules.overFunctorUnitComplexIso
              (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V).inv ≫ β)) := by
  obtain ⟨h, hh⟩ : ∃ h : (Over.map g).obj (Over.mk (𝟙 W)) ⟶ Over.mk (𝟙 V),
      h = Over.homMk g (by simp) := ⟨_, rfl⟩
  have hone : ((X.restrictComplex (structureSheafComplex X) V).X 0).val.map h.op
      (1 : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op V)) =
      (1 : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)) := by
    subst hh
    exact PresheafOfModules.unit_map_one (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj g.op
  have hnat := PresheafOfModules.naturality_apply (β.f 0).val h.op
    (1 : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op V))
  have hL : SheafOfModules.cocycleOfOver (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        ((SheafOfModules.overFunctorUnitComplexIso
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).inv ≫
          restrictComplexMapAlong X g β) =
      (β.f 0).val.app (op ((Over.map g).obj (Over.mk (𝟙 W))))
        (1 : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op W)) := rfl
  have hR : SheafOfModules.cocycleOfOver (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        ((SheafOfModules.overFunctorUnitComplexIso
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V).inv ≫ β) =
      (β.f 0).val.app (op (Over.mk (𝟙 V)))
        (1 : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op V)) := rfl
  rw [hL, hR, ← hone, hnat]
  subst hh
  rfl

variable [HasSheafify X.J AddCommGrpCat.{u}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
variable [hCoevDer : ∀ W : X.C,
  HasDerivedCategory.{d} (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W))]

/-- The category of sheaves of modules over the restriction of `O` to the slice `C/W` has a
derived category. -/
local instance coevHasDerivedOver (W : X.C) :
    HasDerivedCategory.{d}
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)) :=
  hCoevDer W

/-- Restriction of sheaves of `O`-modules to the slice `C/W` preserves finite limits. -/
local instance coevPreservesFiniteLimits (W : X.C) :
    PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits W

/-- Restriction of sheaves of `O`-modules to the slice `C/W` preserves finite colimits. -/
local instance coevPreservesFiniteColimits (W : X.C) :
    PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits W

/-- **A morphism of `D(O)` out of the structure sheaf in degree zero is, along the arrows of a
covering sieve of any object `V`, induced by a degree-zero cocycle section.** For `α : O[0] ⟶ F`
in `D(O)` there is a covering sieve of `V` along each of whose arrows `f : W ⟶ V` there is a
section `t` of `F^0` over `W` with `d(t) = 0` such that the restriction of `α` to the slice
`C/W` is the image of the morphism of complexes `O|_W[0] ⟶ F|_W` attached to `t`.

A morphism of `D(O)` out of a strictly perfect complex is locally given by a morphism of complexes
([Stacks, Tag 08FR]), and the morphisms out of `O|_W[0]` correspond to the cocycle sections,
`SheafOfModules.cocycleHomOver`. -/
theorem exists_coveringSieve_cocycleHomOver (V : X.C)
    (F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (α : DerivedCategory.Q.obj (structureSheafComplex X) ⟶ DerivedCategory.Q.obj F) :
    ∃ S : Sieve V, S ∈ X.J V ∧
      ∀ ⦃W : X.C⦄ (f : W ⟶ V), S f →
        ∃ (t : (F.X 0).val.obj (op W)) (ht : (F.d 0 1).val.app (op W) t = 0),
          (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
            W).mapDerivedCategory.map α ≫
              (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
                W).mapDerivedCategoryFactors.hom.app F =
            (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
              W).mapDerivedCategoryFactors.hom.app
                (structureSheafComplex X) ≫
              DerivedCategory.Q.map
                ((SheafOfModules.overFunctorUnitComplexIso
                    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).hom ≫
                  SheafOfModules.cocycleHomOver (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
                    F W t ht) := by
  obtain ⟨S, hS, hβ⟩ := exists_coveringSieve_restrictComplexMap X
    (isStrictlyPerfect_restrictComplex_structureSheafComplex X V) α
  refine ⟨S, hS, ?_⟩
  intro W f hf
  obtain ⟨β, hβW⟩ := hβ f hf
  refine ⟨SheafOfModules.cocycleOfOver (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      ((SheafOfModules.overFunctorUnitComplexIso
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).inv ≫ β),
    SheafOfModules.cocycleOfOver_d (DCAG.SheafOfModules.Tensor.ringSheaf X.O) _, hβW.trans ?_⟩
  refine congrArg (fun φ => _ ≫ DerivedCategory.Q.map φ) ?_
  rw [← SheafOfModules.eq_cocycleHomOver (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
    ((SheafOfModules.overFunctorUnitComplexIso
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).inv ≫ β), ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]


/-- **A morphism from the unit of `D(O)` is locally given by a section.** Let `M^•` and `N^•` be
K-flat complexes of `O`-modules and let `η : 𝟙 ⟶ Q(M^•) ⊗^L Q(N^•)` be a morphism of `D(O)` out of
the monoidal unit, for instance the coevaluation of an exact pairing. Then every
object `V` of `C` admits a covering sieve along each of whose arrows `f : W ⟶ V` there is a
degree-zero cocycle section `t` of `Tot(M^• ⊗_O N^•)` over `W` inducing the restriction of `η` to
the slice `C/W`. -/
theorem exists_coveringSieve_coevaluationSection (V : X.C)
    (Mc Nc : DCAG.SheafOfModules.DerivedMonoidal.Complexes X.O)
    (hM : DCAG.SheafOfModules.DerivedMonoidal.KFlat X.O Mc)
    (hN : DCAG.SheafOfModules.DerivedMonoidal.KFlat X.O Nc)
    (η : letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.O
      𝟙_ (DCAG.SheafOfModules.DerivedMonoidal.DerivedModules X.O) ⟶
        DerivedCategory.Q.obj Mc ⊗ DerivedCategory.Q.obj Nc) :
    ∃ S : Sieve V, S ∈ X.J V ∧
      ∀ ⦃W : X.C⦄ (f : W ⟶ V), S f →
        ∃ (t : (((Mc ⊗ Nc : DCAG.SheafOfModules.DerivedMonoidal.Complexes X.O)).X
            0).val.obj (op W))
          (ht : (((Mc ⊗ Nc : DCAG.SheafOfModules.DerivedMonoidal.Complexes X.O)).d
            0 1).val.app (op W) t = 0),
          (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
            W).mapDerivedCategory.map
                (coevaluationUnitHom X Mc Nc hM hN η) ≫
              (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
                W).mapDerivedCategoryFactors.hom.app
                ((Mc ⊗ Nc : DCAG.SheafOfModules.DerivedMonoidal.Complexes X.O)) =
            (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
              W).mapDerivedCategoryFactors.hom.app
                (structureSheafComplex X) ≫
              DerivedCategory.Q.map
                ((SheafOfModules.overFunctorUnitComplexIso
                    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W).hom ≫
                  SheafOfModules.cocycleHomOver (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
                    ((Mc ⊗ Nc : DCAG.SheafOfModules.DerivedMonoidal.Complexes X.O))
                    W t ht) :=
  exists_coveringSieve_cocycleHomOver X V _ (coevaluationUnitHom X Mc Nc hM hN η)

end AlgebraicGeometry.RingedSite

end
