/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafHomCounitTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomEvaluationBijection
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsViaAKInjectiveModel
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# The evaluation morphism and the homothety of an object of `D(𝒪_X)`

Let `K` and `M` be objects of the derived category of a ringed space `(X, 𝒪_X)`. The evaluation
morphism `e_{K,M} : R𝓗om(K, M) ⊗^L K ⟶ M` makes `R𝓗om(K, M)` an internal Hom of `K` and `M`. So
`e_{K,M}` is an isomorphism if and only if `e_{K,M ⊗ L}` is one, for an invertible object `L`. If
the homothety `𝒪_X ⟶ R𝓗om(K, K)` is an isomorphism, then so is `e_{K,K ⊗ L}`.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafHomothety`: the homothety.

## Main results

* `DCAG.SheafOfModules.tensorHomBijective_derivedSheafHomCounit`: the derived internal Hom is an
  internal Hom.
* `DCAG.SheafOfModules.isIso_derivedSheafHomCounit_iff_of_isInvertible`: the evaluation after a
  tensor product with an invertible object.
* `DCAG.SheafOfModules.isIso_derivedSheafHomCounit_of_isIso_derivedSheafHomothety`: the evaluation
  from the homothety.

## References

* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-! ### The evaluation morphism exhibits the derived internal hom -/

/-- For `a : Z ⟶ R𝓗om(K, M)`, the composite `a ▷ K ≫ e_{K,M}` is the morphism `Z ⊗^L K ⟶ M` that
corresponds to `a`. -/
theorem whiskerRight_comp_derivedSheafHomCounit
    (K M Z : DerivedCategory (StructureSheafModules Rc))
    (a : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M) :
    letI := derivedMonoidalStructure Rc
    a ▷ K ≫ derivedSheafHomCounit Rc K M = derivedSheafHomTensorEquiv Rc Z K M a := by
  let := derivedMonoidalStructure Rc
  have hnat : ∀ (b : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M)
      (g : ((derivedSheafHom Rc).obj (op K)).obj M ⟶ ((derivedSheafHom Rc).obj (op K)).obj M),
      RingedSite.derivedCurryHomEquiv (ringedSite Rc) Z K M (b ≫ g) =
        b ▷ K ≫ RingedSite.derivedCurryHomEquiv (ringedSite Rc)
          (((derivedSheafHom Rc).obj (op K)).obj M) K M g :=
    fun b g ↦ RingedSite.derivedCurryHomEquiv_naturality_source (ringedSite Rc) b g
  have hcounit : derivedSheafHomCounit Rc K M =
      RingedSite.derivedCurryHomEquiv (ringedSite Rc)
        (((derivedSheafHom Rc).obj (op K)).obj M) K M
        (𝟙 (((derivedSheafHom Rc).obj (op K)).obj M)) := rfl
  rw [hcounit]
  have h0 := hnat a (𝟙 (((derivedSheafHom Rc).obj (op K)).obj M))
  exact h0.symm.trans
    (congrArg (fun v : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M ↦
      RingedSite.derivedCurryHomEquiv (ringedSite Rc) Z K M v) (Category.comp_id a))

/-- For every object `Z`, the map `a ↦ a ▷ K ≫ e_{K,M}` from morphisms `Z ⟶ R𝓗om(K, M)` to morphisms
`Z ⊗^L K ⟶ M` is bijective. -/
theorem tensorHomBijective_derivedSheafHomCounit
    (K M : DerivedCategory (StructureSheafModules Rc))
    (Z : DerivedCategory (StructureSheafModules Rc)) :
    letI := derivedMonoidalStructure Rc
    Function.Bijective fun a : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M ↦
      a ▷ K ≫ derivedSheafHomCounit Rc K M := by
  let := derivedMonoidalStructure Rc
  have hfun : (fun a : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M ↦
        a ▷ K ≫ derivedSheafHomCounit Rc K M) =
      ⇑(derivedSheafHomTensorEquiv Rc Z K M) :=
    funext fun a ↦ whiskerRight_comp_derivedSheafHomCounit Rc K M Z a
  rw [hfun]
  exact (derivedSheafHomTensorEquiv Rc Z K M).bijective

/-! ### Moving the target by an invertible object -/

/-- Let `L` be an invertible object of `D(𝒪_X)` and `M ⊗^L L ≅ M'`. The evaluation morphism of `K`
and `M'` is an isomorphism if and only if that of `K` and `M` is. -/
theorem isIso_derivedSheafHomCounit_iff_of_isInvertible
    (K M M' : DerivedCategory (StructureSheafModules Rc))
    {L : DerivedCategory (StructureSheafModules Rc)}
    (hL : letI := derivedMonoidalStructure Rc; MonoidalCategory.IsInvertible L)
    (u : letI := derivedMonoidalStructure Rc; M ⊗ L ≅ M') :
    IsIso (derivedSheafHomCounit Rc K M') ↔ IsIso (derivedSheafHomCounit Rc K M) := by
  let := derivedMonoidalStructure Rc
  let := derivedSymmetricStructure Rc
  exact MonoidalCategory.isIso_iff_of_tensorHomBijective_of_isInvertible
    (derivedSheafHomCounit Rc K M) (derivedSheafHomCounit Rc K M')
    (tensorHomBijective_derivedSheafHomCounit Rc K M)
    (tensorHomBijective_derivedSheafHomCounit Rc K M') hL u

/-! ### The homothety and the diagonal -/

/-- The homothety `𝒪_X ⟶ R𝓗om(K, K)` of an object `K` of `D(𝒪_X)`. It corresponds to the left unitor
`𝒪_X ⊗^L K ≅ K`. -/
def derivedSheafHomothety (K : DerivedCategory (StructureSheafModules Rc)) :
    letI := derivedMonoidalStructure Rc
    𝟙_ (DerivedCategory (StructureSheafModules Rc)) ⟶
      ((derivedSheafHom Rc).obj (op K)).obj K :=
  let := derivedMonoidalStructure Rc
  Function.surjInv
    (tensorHomBijective_derivedSheafHomCounit Rc K K
      (𝟙_ (DerivedCategory (StructureSheafModules Rc)))).surjective (λ_ K).hom

/-- The homothety tensored with `K` and followed by the evaluation is the left unitor. -/
theorem whiskerRight_derivedSheafHomothety_comp
    (K : DerivedCategory (StructureSheafModules Rc)) :
    letI := derivedMonoidalStructure Rc
    derivedSheafHomothety Rc K ▷ K ≫ derivedSheafHomCounit Rc K K = (λ_ K).hom :=
  let := derivedMonoidalStructure Rc
  Function.surjInv_eq
    (tensorHomBijective_derivedSheafHomCounit Rc K K
      (𝟙_ (DerivedCategory (StructureSheafModules Rc)))).surjective (λ_ K).hom

/-- If the homothety `𝒪_X ⟶ R𝓗om(K, K)` is an isomorphism, then so is the evaluation
`R𝓗om(K, K) ⊗^L K ⟶ K`. -/
theorem isIso_derivedSheafHomCounit_self_of_isIso_derivedSheafHomothety
    (K : DerivedCategory (StructureSheafModules Rc))
    (h : IsIso (derivedSheafHomothety Rc K)) :
    IsIso (derivedSheafHomCounit Rc K K) := by
  let := derivedMonoidalStructure Rc
  have := h
  have : IsIso (derivedSheafHomothety Rc K ▷ K ≫ derivedSheafHomCounit Rc K K) := by
    rw [whiskerRight_derivedSheafHomothety_comp Rc K]
    infer_instance
  exact IsIso.of_isIso_comp_left (derivedSheafHomothety Rc K ▷ K)
    (derivedSheafHomCounit Rc K K)

/-- Let `K ⊗^L L ≅ M` with an invertible object `L`. If the homothety of `K` is an isomorphism, then
so is the evaluation `R𝓗om(K, M) ⊗^L K ⟶ M`. -/
theorem isIso_derivedSheafHomCounit_of_isIso_derivedSheafHomothety
    (K M : DerivedCategory (StructureSheafModules Rc))
    {L : DerivedCategory (StructureSheafModules Rc)}
    (hL : letI := derivedMonoidalStructure Rc; MonoidalCategory.IsInvertible L)
    (u : letI := derivedMonoidalStructure Rc; K ⊗ L ≅ M)
    (h : IsIso (derivedSheafHomothety Rc K)) :
    IsIso (derivedSheafHomCounit Rc K M) :=
  (isIso_derivedSheafHomCounit_iff_of_isInvertible Rc K K M hL u).2
    (isIso_derivedSheafHomCounit_self_of_isIso_derivedSheafHomothety Rc K h)

end DCAG.SheafOfModules

end
