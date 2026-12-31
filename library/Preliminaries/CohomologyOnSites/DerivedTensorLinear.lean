/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackProjectionFormula
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.BifunctorLinear
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorUnitSmul

/-!
# The derived tensor product on a ringed site is linear over the global sections

Let `(𝒞, 𝒪)` be a ringed site and `ψ : R →+* Γ(𝒞, 𝒪)` a ring homomorphism. Then `R` acts on the
`𝒪`-modules, and on the derived category `D(𝒪)`, by multiplication by global sections
(`DCAG.SheafOfModules.linearOver`). The functors `- ⊗_𝒪 M` and `- ⊗^𝐋_𝒪 K` are `R`-linear.

## Main results

* `DCAG.SheafOfModules.linear_sheafTensor_flip_obj`: `- ⊗_𝒪 M` is `R`-linear.
* `DCAG.SheafOfModules.DerivedTensorProduct.linear_tensor_flip_obj`: `- ⊗^𝐋_𝒪 K` is `R`-linear.

## Implementation notes

The objects of the site may live in a larger universe than its morphisms, as they do for the small
étale site of an algebraic space.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RingedSite

universe v c u d

attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.SheafOfModules

/-- **The functor `- ⊗_𝒪 M` is `R`-linear**, for `R` acting through a ring homomorphism
`R →+* Γ(𝒞, 𝒪)`. The proof is AxiomMath's
`AlgebraicGeometry.SheafOfModules.sheafTensorRight_map_globalSectionToEnd`. -/
theorem linear_sheafTensor_flip_obj {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (O : Sheaf J CommRingCat.{u}) [∀ U, IsMulCommutative ((Tensor.ringSheaf O).obj.obj U)]
    {R : Type*} [CommRing R]
    (ψ : R →+* DCAG.Cohomology.SiteModules.GlobalSectionRing (Tensor.ringSheaf O))
    (M : SheafOfModules.{u} (Tensor.ringSheaf O)) :
    letI := linearOver _ ψ
    ((Tensor.sheafTensor.{c, v, u, u, u} O).flip.obj M).Linear R :=
  linear_of_map_globalSmul ψ ψ _ fun a N ↦
    AlgebraicGeometry.SheafOfModules.sheafTensorRight_map_globalSectionToEnd O M
      ⟨(ψ a).1, (ψ a).2⟩ N

variable (X : AlgebraicGeometry.RingedSite.{c, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U, IsMulCommutative ((Tensor.ringSheaf X.O).obj.obj U)]
  {R : Type*} [CommRing R]
  (ψ : R →+* DCAG.Cohomology.SiteModules.GlobalSectionRing (Tensor.ringSheaf X.O))
variable [(Tensor.sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((Tensor.sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (RingedSite.Modules.{c, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctorReg K₁ K₂ (Tensor.sheafTensor X.O) (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d} (RingedSite.Modules.{c, u, u} X)]

/-- **The functor `- ⊗^𝐋_𝒪 K` on `D(𝒪)` is `R`-linear**, for `R` acting through a ring
homomorphism `R →+* Γ(𝒞, 𝒪)`. A K-flat complex `L` representing `K` exists by
[Stacks, Tag 06YS], AxiomMath's `DCAG.SheafOfModules.exists_kFlat_quasiIso`; the functor is
induced by the total tensor complex `Tot(- ⊗ L)` ([Stacks, Tag 06YU]), which is `R`-linear by
AxiomMath's `HomologicalComplex.linear_map₂HomologicalComplex_flip_obj`. -/
theorem DerivedTensorProduct.linear_tensor_flip_obj (T : DerivedTensorProduct.{c, u, u, d} X)
    (K : DerivedModules X) :
    letI : Linear R (RingedSite.Modules.{c, u, u} X) := linearOver _ ψ
    (T.tensor.flip.obj K).Linear R := by
  let _ : Linear R (RingedSite.Modules.{c, u, u} X) := linearOver _ ψ
  obtain ⟨L, p, hL, hp⟩ := exists_kFlat_quasiIso X (DerivedCategory.Q.objPreimage K)
  let e : DerivedCategory.Q.obj L ≅ K :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  have (M : RingedSite.Modules.{c, u, u} X) := linear_sheafTensor_flip_obj X.O ψ M
  let F : CochainComplex (RingedSite.Modules.{c, u, u} X) ℤ ⥤ DerivedModules X :=
    ((Tensor.sheafTensor.{c, u, u, u, u} X.O).map₂HomologicalComplex (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).flip.obj L ⋙ DerivedCategory.Q
  have := HomologicalComplex.linear_map₂HomologicalComplex_flip_obj R
    (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ)
    (Tensor.sheafTensor.{c, u, u, u, u} X.O) (ComplexShape.up ℤ) L
  let : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) F
      (T.tensor.flip.obj (DerivedCategory.Q.obj L)) :=
    ⟨NatIso.ofComponents (fun K' ↦ T.comparisonRight K' L hL) (fun f ↦
      T.comparisonRight_naturality_left f hL)⟩
  have : (T.tensor.flip.obj (DerivedCategory.Q.obj L)).Linear R :=
    (Localization.functor_linear_iff DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) R F
      (T.tensor.flip.obj (DerivedCategory.Q.obj L))).1 inferInstance
  exact Functor.linear_of_iso _ (T.tensor.flip.mapIso e)

end DCAG.SheafOfModules
