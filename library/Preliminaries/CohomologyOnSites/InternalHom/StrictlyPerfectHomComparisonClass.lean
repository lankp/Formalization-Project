/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/StrictlyPerfectHomComparisonClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsAgreement
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalHomsFromCocycles
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CohomologyOnSites.KFlat.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomKFlatSite
import Preliminaries.Tags.StacksAttribute

/-! # The comparison `strictlyPerfectHomComparison` as a degree-zero global hypercohomology class

Let `(C, O)` be a ringed site and let `E`, `F` be complexes of `O`-modules. The comparison of the
class of the internal Hom complex with the derived internal Hom

`σ : Q(SheafHom(E, F)) ⟶ RSheafHom(QE, QF)`

is `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison`, and
`AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv` identifies the degree-zero global
hypercohomology of a derived internal Hom with a group of morphisms of `D(O)`,

`H⁰(C, RSheafHom(L, M)) = Hom_{D(O)}(L, M)`.

This file exhibits the class of `H⁰(C, RSheafHom(Q(SheafHom(E, F)), RSheafHom(QE, QF)))` that this
identification carries to `σ`. The morphism `σ` is the class of the morphism of complexes
`SheafHom(E, 𝜀_F)`, with `𝜀_F : F ⟶ R F` the K-injective augmentation, followed by an isomorphism
of `D(O)`, and its class is the class of `SheafHom(E, 𝜀_F)` pushed along that isomorphism. The
description takes two K-flatness hypotheses: `hE` on `E` and `hEF` on `SheafHom(E, F)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedGlobalSectionsClassOfHomComp`: the degree-zero global
  hypercohomology class of `RSheafHom(QA, M)` attached to a morphism of complexes `f : A ⟶ J`
  into a K-injective complex followed by an arbitrary morphism `ψ : QJ ⟶ M` of `D(O)`, for `A`
  K-flat.

## Main results

* `derivedSheafHomGlobalSectionsEquiv_apply_eq_ofKFlat`: at the class of a K-flat complex and the
  class of a K-injective complex, `derivedSheafHomGlobalSectionsEquiv` agrees with
  `derivedSheafHomGlobalSectionsEquivOfKFlat`.
* `derivedSheafHomGlobalSectionsEquiv_derivedGlobalSectionsClassOfHomComp`:
  `derivedSheafHomGlobalSectionsEquiv` sends `derivedGlobalSectionsClassOfHomComp` to
  `Q.map f ≫ ψ`.

All names are in the namespace `AlgebraicGeometry.RingedSite`.

## References

* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A96](https://stacks.math.columbia.edu/tag/0A96)
* [Stacks Project, Tag 0GM5](https://stacks.math.columbia.edu/tag/0GM5)
* [Stacks Project, Tag 0GM7](https://stacks.math.columbia.edu/tag/0GM7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u,
    u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-! ### The identification at a K-flat and a K-injective complex -/

/-- At the class of a K-flat complex `A` and the class of a K-injective complex `I`, the
identification `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv` agrees with
`AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquivOfKFlat` at `A` and `I`. -/
theorem derivedSheafHomGlobalSectionsEquiv_apply_eq_ofKFlat
    {A I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj I))) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj I) x =
      derivedSheafHomGlobalSectionsEquivOfKFlat X A I hA x := by
  have h0 : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections X).map
          (derivedSheafHomObjectsModelIso X (Iso.refl (DerivedCategory.Q.obj A))
            (Iso.refl (DerivedCategory.Q.obj I))).hom) x = x := by
    rw [AlgebraicGeometry.RingedSite.derivedSheafHomObjectsModelIso_refl]
    simp
  refine (derivedSheafHomGlobalSectionsEquiv_apply_of_isKFlat X hA (Iso.refl _)
    (Iso.refl _) x).trans ?_
  refine (congrArg (fun z => (Iso.refl (DerivedCategory.Q.obj A)).inv ≫
    derivedSheafHomGlobalSectionsEquivOfKFlat X A I hA z ≫
      (Iso.refl (DerivedCategory.Q.obj I)).hom) h0).trans ?_
  simp

/-! ### The class of a morphism of complexes followed by a morphism of `D(O)` -/

/-- The degree-zero global hypercohomology class of `RSheafHom(QA, M)` attached to a morphism of
complexes followed by a morphism of `D(O)`. For `A` K-flat, `J` K-injective, `f : A ⟶ J` a
morphism of complexes and `ψ : QJ ⟶ M` an arbitrary morphism of `D(O)`, it is the class of `f`
(`AlgebraicGeometry.RingedSite.derivedGlobalSectionsClassOfHomOfKFlat`) pushed along the covariant
functoriality of the derived internal Hom in `ψ`. -/
def derivedGlobalSectionsClassOfHomComp
    (A J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (f : A ⟶ J)
    {M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (ψ : DerivedCategory.Q.obj J ⟶ M) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj M)) : Type u) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
    ((derivedModuleGlobalSections X).map
      (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map ψ))
    (derivedGlobalSectionsClassOfHomOfKFlat X A J hA f)

/-- The identification `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv` sends
`derivedGlobalSectionsClassOfHomComp X A J hA f ψ` to `Q.map f ≫ ψ`, for `A` K-flat, `J`
K-injective, `f : A ⟶ J` a morphism of complexes and `ψ : QJ ⟶ M` a morphism of `D(O)`. -/
theorem derivedSheafHomGlobalSectionsEquiv_derivedGlobalSectionsClassOfHomComp
    (A J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (f : A ⟶ J)
    {M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (ψ : DerivedCategory.Q.obj J ⟶ M) :
    derivedSheafHomGlobalSectionsEquiv X (DerivedCategory.Q.obj A) M
        (derivedGlobalSectionsClassOfHomComp X A J hA f ψ) =
      DerivedCategory.Q.map f ≫ ψ :=
  (derivedSheafHomGlobalSectionsEquiv_naturality_target X (DerivedCategory.Q.obj A) ψ _).trans
    (congrArg (fun φ => φ ≫ ψ)
      ((derivedSheafHomGlobalSectionsEquiv_apply_eq_ofKFlat X hA _).trans
        (derivedSheafHomGlobalSectionsEquivOfKFlat_derivedGlobalSectionsClassOfHomOfKFlat
          X A J hA f)))

end AlgebraicGeometry.RingedSite

end
