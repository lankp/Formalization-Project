/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCurryingOnARingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingNaturality

/-!
# The derived internal Hom out of a derived tensor product

Let `K`, `L`, `M` be objects of the derived category of a ringed space `(X, O_X)`. There is an
isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗^L L, M)`, natural in all three objects.
On `H⁰(X, -)` it is the bijection between morphisms `K ⟶ RSheafHom(L, M)` and `K ⊗^L L ⟶ M`.

## Main definitions

* `DCAG.SheafOfModules.derivedCurryIso`: the isomorphism.
* `DCAG.SheafOfModules.derivedCurryNatIso`: the isomorphism of functors.

## Main results

* `DCAG.SheafOfModules.derivedSheafHomTensorEquiv_eq_globalSectionsCurry`: the isomorphism on
  `H⁰(X, -)`.

## References

* [Stacks Project, Tag 08DJ](https://stacks.math.columbia.edu/tag/08DJ)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 0A8M](https://stacks.math.columbia.edu/tag/0A8M)
* [Stacks Project, Tag 0A8T](https://stacks.math.columbia.edu/tag/0A8T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology.ModuleSections

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- The triples of objects of `D(O_X)`, contravariant in the first two variables. It is reducible
since it only abbreviates a product category. -/
abbrev derivedTriples :=
  (DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc)))ᵒᵖ ×
    (DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc)))ᵒᵖ ×
      DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc))

/-- The functor `(K, L, M) ↦ RSheafHom(K, RSheafHom(L, M))`. It is reducible since it only
abbreviates the one of the ringed site. -/
abbrev iteratedDerivedSheafHomFunctor :
    derivedTriples Rc ⥤ DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc)) :=
  RingedSite.iteratedHomFunctor (ringedSite Rc)

/-- The functor `(K, L, M) ↦ RSheafHom(K ⊗^L L, M)`. It is reducible since it only abbreviates the
one of the ringed site. -/
abbrev derivedTensorSheafHomFunctor :
    derivedTriples Rc ⥤ DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc)) :=
  RingedSite.tensorHomFunctor (ringedSite Rc)

/-- The isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗^L L, M)` for objects of `D(O_X)`.
It is reducible since it only abbreviates the one of the ringed site. -/
abbrev derivedCurryIso (K L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc))) :
    ((derivedSheafHom Rc).obj (op K)).obj (((derivedSheafHom Rc).obj (op L)).obj M) ≅
      ((derivedSheafHom Rc).obj (op (((derivedTensor Rc).obj K).obj L))).obj M :=
  RingedSite.derivedCurryIso (ringedSite Rc) K L M

/-- The isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗^L L, M)` as an isomorphism of
functors in `K`, `L`, `M`. It is reducible since it only abbreviates the one of the ringed site. -/
abbrev derivedCurryNatIso :
    iteratedDerivedSheafHomFunctor Rc ≅ derivedTensorSheafHomFunctor Rc :=
  RingedSite.derivedCurryNatIso (ringedSite Rc)

/-- The components of the isomorphism of trifunctors are the canonical isomorphisms. -/
theorem derivedCurryNatIso_hom_app
    (K L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc))) :
    (derivedCurryNatIso Rc).hom.app (op K, op L, M) = (derivedCurryIso Rc K L M).hom :=
  RingedSite.derivedCurryNatIso_hom_app (ringedSite Rc) K L M

/-- The isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗^L L, M)` is natural in `K`, `L`
and `M`. -/
theorem derivedCurryIso_natural
    {K K' L L' M M' : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc))}
    (k : K' ⟶ K) (l : L' ⟶ L) (m : M ⟶ M') :
    derivedSheafHomMap Rc k (derivedSheafHomMap Rc l m) ≫ (derivedCurryIso Rc K' L' M').hom =
      (derivedCurryIso Rc K L M).hom ≫
        derivedSheafHomMap Rc (derivedTensorMap Rc k l) m := by
  have h := (derivedCurryNatIso Rc).hom.naturality
    (show ((op K, op L, M) : derivedTriples Rc) ⟶ (op K', op L', M') from (k.op, l.op, m))
  rw [derivedCurryNatIso_hom_app, derivedCurryNatIso_hom_app] at h
  exact h

section GlobalSections

/-- The bijection between morphisms `K ⟶ RSheafHom(L, M)` and `K ⊗^L L ⟶ M` is the one of the ringed
site. -/
theorem derivedSheafHomTensorEquiv_eq
    (K L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc))) :
    derivedSheafHomTensorEquiv Rc K L M =
      RingedSite.derivedCurryHomEquiv (ringedSite Rc) K L M :=
  rfl

/-- The bijection between morphisms `K ⟶ RSheafHom(L, M)` and `K ⊗^L L ⟶ M` is the isomorphism
`derivedCurryIso` on `H⁰(X, -)`, under the identification of `H⁰(X, RSheafHom(-, -))` with
morphisms. -/
theorem derivedSheafHomTensorEquiv_eq_globalSectionsCurry
    (K L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc))) :
    derivedSheafHomTensorEquiv Rc K L M =
      @AddEquiv.trans _ _ _
        (Preadditive.homGroup (C := DerivedCategory (StructureSheafModules Rc)) K
          (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M)).toAdd _
        (Preadditive.homGroup (C := DerivedCategory (StructureSheafModules Rc))
          (((derivedTensorProductFunctor (ringedSite Rc)).obj K).obj L) M).toAdd
        (@AddEquiv.symm _ _ _
          (Preadditive.homGroup (C := DerivedCategory (StructureSheafModules Rc)) K
            (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M)).toAdd
          (derivedSheafHomGlobalSectionsEquiv Rc K
            (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj
              (op L)).obj M)))
        (@AddEquiv.trans _ _ _ _ _
          (Preadditive.homGroup (C := DerivedCategory (StructureSheafModules Rc))
            (((derivedTensorProductFunctor (ringedSite Rc)).obj K).obj L) M).toAdd
          (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
              ((derivedModuleGlobalSections (ringedSite Rc)).mapIso
                (RingedSite.derivedCurryIso (ringedSite Rc) K L
                  M))).addCommGroupIsoToAddEquiv)
          (derivedSheafHomGlobalSectionsEquiv Rc
            (((derivedTensorProductFunctor (ringedSite Rc)).obj K).obj L) M)) :=
  rfl

/-- `derivedSheafHomTensorEquiv_eq_globalSectionsCurry` elementwise: the bijection of
Stacks 08DI sends the class of a degree-zero global hypercohomology class of
`RSheafHom(K, RSheafHom(L, M))` to the class of its image under `H⁰(X, -)` of the derived
currying isomorphism. -/
theorem derivedSheafHomTensorEquiv_globalSections
    (K L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf Rc)))
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op K)).obj
          (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M))) :
        Type u)) :
    derivedSheafHomTensorEquiv Rc K L M
        (derivedSheafHomGlobalSectionsEquiv Rc K
          (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M) x) =
      derivedSheafHomGlobalSectionsEquiv Rc
          (((derivedTensorProductFunctor (ringedSite Rc)).obj K).obj L) M
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections (ringedSite Rc)).map
            (RingedSite.derivedCurryIso (ringedSite Rc) K L M).hom) x) := by
  refine (congrArg (fun equivalence ↦ equivalence
    (derivedSheafHomGlobalSectionsEquiv Rc K
      (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M) x))
    (derivedSheafHomTensorEquiv_eq_globalSectionsCurry Rc K L M)).trans ?_
  exact congrArg (fun sectionValue ↦ derivedSheafHomGlobalSectionsEquiv Rc
      (((derivedTensorProductFunctor (ringedSite Rc)).obj K).obj L) M
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections (ringedSite Rc)).map
            (RingedSite.derivedCurryIso (ringedSite Rc) K L M).hom) sectionValue))
    (@AddEquiv.symm_apply_apply _ _ _
      (Preadditive.homGroup (C := DerivedCategory (StructureSheafModules Rc)) K
        (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M)).toAdd
      (derivedSheafHomGlobalSectionsEquiv Rc K
        (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M)) x)

end GlobalSections

end DCAG.SheafOfModules

end
