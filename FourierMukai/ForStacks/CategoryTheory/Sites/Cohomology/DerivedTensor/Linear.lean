/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafTensorUnitSmul
public import StacksFrontier.Algebra.Homology.BifunctorLinear
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.DerivedPullbackProjectionFormula
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Interface
public import StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.Resolution
public import StacksFrontier.CategoryTheory.Sites.Modules.GlobalSmulFunctoriality

/-!
# The derived tensor product on a ringed site is linear over the global sections

Let `(𝒞, 𝒪)` be a ringed site and `ψ : R →+* Γ(𝒞, 𝒪)` a ring homomorphism. Then `R` acts on the
`𝒪`-modules, and on the derived category `D(𝒪)`, by multiplication by global sections
(`Stacks.SheafOfModules.linearOver`). The functors `- ⊗_𝒪 M` and `- ⊗^𝐋_𝒪 K` are `R`-linear.

## Main results

* `Stacks.SheafOfModules.linear_sheafTensor_flip_obj`: `- ⊗_𝒪 M` is `R`-linear.
* `Stacks.SheafOfModules.DerivedTensorProduct.linear_tensor_flip_obj`: `- ⊗^𝐋_𝒪 K` is `R`-linear.

## Implementation notes

The objects of the site may live in a larger universe than its morphisms, as they do for the small
étale site of an algebraic space.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.RingedSite

universe v c u d

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace Stacks.SheafOfModules

/-- **The functor `- ⊗_𝒪 M` is `R`-linear**, for `R` acting through a ring homomorphism
`R →+* Γ(𝒞, 𝒪)`. The proof is AxiomMath's
`AlgebraicGeometry.SheafOfModules.sheafTensorRight_map_globalSectionToEnd`. -/
theorem linear_sheafTensor_flip_obj {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (O : Sheaf J CommRingCat.{u}) [∀ U, IsMulCommutative ((Tensor.ringSheaf O).obj.obj U)]
    {R : Type*} [CommRing R]
    (ψ : R →+* Stacks.Cohomology.SiteModules.GlobalSectionRing (Tensor.ringSheaf O))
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
  (ψ : R →+* Stacks.Cohomology.SiteModules.GlobalSectionRing (Tensor.ringSheaf X.O))
variable [(Tensor.sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((Tensor.sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (Modules.{c, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctorReg K₁ K₂ (Tensor.sheafTensor X.O) (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d} (Modules.{c, u, u} X)]

/-- **The functor `- ⊗^𝐋_𝒪 K` on `D(𝒪)` is `R`-linear**, for `R` acting through a ring
homomorphism `R →+* Γ(𝒞, 𝒪)`. A K-flat complex `L` representing `K` exists by
[Stacks, Tag 06YS], AxiomMath's `Stacks.SheafOfModules.exists_kFlat_quasiIso`; the functor is
induced by the total tensor complex `Tot(- ⊗ L)` ([Stacks, Tag 06YU]), which is `R`-linear by
AxiomMath's `HomologicalComplex.linear_map₂HomologicalComplex_flip_obj`. -/
theorem DerivedTensorProduct.linear_tensor_flip_obj (T : DerivedTensorProduct.{c, u, u, d} X)
    (K : DerivedModules X) :
    letI : Linear R (Modules.{c, u, u} X) := linearOver _ ψ
    (T.tensor.flip.obj K).Linear R := by
  let _ : Linear R (Modules.{c, u, u} X) := linearOver _ ψ
  obtain ⟨L, p, hL, hp⟩ := exists_kFlat_quasiIso X (DerivedCategory.Q.objPreimage K)
  let e : DerivedCategory.Q.obj L ≅ K :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  have (M : Modules.{c, u, u} X) := linear_sheafTensor_flip_obj X.O ψ M
  let F : CochainComplex (Modules.{c, u, u} X) ℤ ⥤ DerivedModules X :=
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

end Stacks.SheafOfModules
