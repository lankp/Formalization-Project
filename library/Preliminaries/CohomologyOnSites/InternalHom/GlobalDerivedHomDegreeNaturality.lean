/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomDegreeNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift

/-!
# The isomorphism `Hⁿ(RHom(K, L)) ≅ Hom(K, L[n])` is natural

Let `(C, O)` be a ringed site. The isomorphism `Hⁿ(RHom(K, L)) ≅ Hom(K, L[n])` is natural in
`K`, `L ∈ D(O)`.

## Main results

* `AlgebraicGeometry.RingedSite.globalDerivedHomDegreeEquiv_naturality`: this statement.

## References

* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `Hⁿ(RHom(K, L)) ≅ Hom(K, L[n])` is the composite of
`Hⁿ(RHom(K, L)) ≅ H⁰(RHom(K, L)[n]) ≅ H⁰(RHom(K, L[n]))` with
`H⁰(RHom(K, L[n])) ≅ Hom(K, L[n])`. -/
theorem globalDerivedHomDegreeEquiv_apply
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (n : ℤ)
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj L)) : Type u)) :
    globalDerivedHomDegreeEquiv X K L n x =
      derivedSheafHomGlobalSectionsEquiv X K (L⟦n⟧)
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((((derivedModuleGlobalSections X).commShiftIso n).app
                (((derivedSheafHomBifunctor X).obj (op K)).obj L)).inv ≫
            (derivedModuleGlobalSections X).map (derivedSheafHomTargetShiftIso X K L n).inv)
          (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).isoShift n).inv.app
            ((derivedModuleGlobalSections X).obj
              (((derivedSheafHomBifunctor X).obj (op K)).obj L)) x)) := rfl

/-- The isomorphism `Hⁿ(RHom(K, L)) ≅ Hom(K, L[n])` is natural in `K` and `L`. -/
theorem globalDerivedHomDegreeEquiv_naturality
    {K K' L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (φ : K' ⟶ K) (ψ : L ⟶ L') (n : ℤ)
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj L)) : Type u)) :
    globalDerivedHomDegreeEquiv X K' L' n
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
          ((derivedModuleGlobalSections X).map
            (((derivedSheafHomBifunctor X).map φ.op).app L ≫
              ((derivedSheafHomBifunctor X).obj (op K')).map ψ)) x) =
      φ ≫ globalDerivedHomDegreeEquiv X K L n x ≫ ψ⟦n⟧' := by
  let t := ((derivedSheafHomBifunctor X).map φ.op).app L ≫
    ((derivedSheafHomBifunctor X).obj (op K')).map ψ
  have h₁ : t⟦n⟧' ≫ (derivedSheafHomTargetShiftIso X K' L' n).inv =
      (derivedSheafHomTargetShiftIso X K L n).inv ≫
        (((derivedSheafHomBifunctor X).map φ.op).app (L⟦n⟧) ≫
          ((derivedSheafHomBifunctor X).obj (op K')).map (ψ⟦n⟧')) := by
    rw [Iso.comp_inv_eq, Category.assoc, derivedSheafHomTargetShiftIso_hom_naturality,
      Iso.inv_hom_id_assoc]
  have h₂ : CommSq (((derivedModuleGlobalSections X).commShiftIso n).inv.app _)
      (((derivedModuleGlobalSections X).map t)⟦n⟧')
      ((derivedModuleGlobalSections X).map (t⟦n⟧'))
      (((derivedModuleGlobalSections X).commShiftIso n).inv.app _) :=
    ⟨(((derivedModuleGlobalSections X).commShiftIso n).inv.naturality t).symm⟩
  have h₃ := (h₂.horiz_comp ((derivedModuleGlobalSections X).map_commSq ⟨h₁.symm⟩)).map
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0)
  have h₄ : CommSq (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).isoShift n).inv.app _)
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        ((derivedModuleGlobalSections X).map t))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        (((derivedModuleGlobalSections X).map t)⟦n⟧'))
      (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).isoShift n).inv.app _) :=
    ⟨(Functor.isoShift_inv_naturality (F := DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0) n
      ((derivedModuleGlobalSections X).map t)).symm⟩
  rw [globalDerivedHomDegreeEquiv_apply, globalDerivedHomDegreeEquiv_apply,
    ← derivedSheafHomGlobalSectionsEquiv_naturality]
  exact congrArg _ (ConcreteCategory.congr_hom (h₄.horiz_comp h₃).w x).symm

end AlgebraicGeometry.RingedSite

end
