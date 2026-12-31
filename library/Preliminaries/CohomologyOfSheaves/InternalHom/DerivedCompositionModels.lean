/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCompositionModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHomEvaluation.EvaluationModels
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexCompositionComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex

/-!
# Invertibility of the composition morphism of derived internal Homs

Let `K`, `L`, `M` be objects of the derived category of a ringed site. For K-injective
representatives of `L` and `M` and a K-flat representative of `RSheafHom(K, L)`, the composition
morphism `RSheafHom(L, M) ⊗^L RSheafHom(K, L) ⟶ RSheafHom(K, M)` is given by a morphism of
complexes. It is an isomorphism if and only if this morphism is a quasi-isomorphism, which is a
local condition.

## Main definitions

* `AlgebraicGeometry.RingedSite.compositionMapOfModels`: the morphism of complexes.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomComposition_iff_quasiIso_ofModels`: the
  criterion.
* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomComposition_of_coversTop`: the local criterion.

## References

* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u d

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})

/-- For a morphism `f : H ⟶ SheafHom(K, J)` of complexes, the morphism `Tot(SheafHom(J, I) ⊗ H) ⟶
Tot(SheafHom(J, I) ⊗ SheafHom(K, J)) ⟶ SheafHom(K, I)` given by `f` and composition. -/
def compositionMapOfModels
    (K J I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    {H : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : H ⟶ (sheafHomComplex X K J).obj) :
    tensorTotal X (sheafHomComplex X J I).obj H ⟶ (sheafHomComplex X K I).obj :=
  tensorTotalMap X (𝟙 (sheafHomComplex X J I).obj) f ≫ compositionMap X K J I

variable
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O))]
  (T : DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X)
  (Hd : DerivedInternalHom.{u, d} X)

section Models

variable
  (K J I H : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)

/-- Let `J` and `I` be K-injective, `H` K-flat and `f : H ⟶ SheafHom(K, J)` a quasi-isomorphism. The
composition morphism is an isomorphism if and only if `compositionMapOfModels` is one in the derived
category. -/
theorem isIso_derivedSheafHomComposition_iff_isIso_Q_map
    [J.IsKInjective] [I.IsKInjective]
    (hH : DCAG.SheafOfModules.IsKFlat X.O H)
    (f : H ⟶ (sheafHomComplex X K J).obj) (hf : IsIso (DerivedCategory.Q.map f)) :
    IsIso (derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj J) (DerivedCategory.Q.obj I)) ↔
      IsIso (DerivedCategory.Q.map (compositionMapOfModels X K J I f)) := by
  have hmodel := derivedSheafHomComposition_kFlatModel X T Hd K J I H hH f
  have hf' : IsIso (DerivedCategory.Q.map f ≫ (Hd.homComparison K J).inv) := by
    have := hf
    infer_instance
  have hlead : IsIso ((T.tensor.obj ((Hd.hom.obj (op (DerivedCategory.Q.obj J))).obj
      (DerivedCategory.Q.obj I))).map
        (DerivedCategory.Q.map f ≫ (Hd.homComparison K J).inv)) :=
    Functor.map_isIso _ _
  constructor
  · intro hcomp
    have h : IsIso ((derivedEvaluationSourceComparison X T Hd H J I hH).hom ≫
        DerivedCategory.Q.map (compositionMapOfModels X K J I f)) := by
      rw [compositionMapOfModels, CategoryTheory.Functor.map_comp, ← hmodel]
      infer_instance
    exact IsIso.of_isIso_comp_left (derivedEvaluationSourceComparison X T Hd H J I hH).hom
      (DerivedCategory.Q.map (compositionMapOfModels X K J I f))
  · intro hmap
    have hrhs : IsIso ((derivedEvaluationSourceComparison X T Hd H J I hH).hom ≫
        DerivedCategory.Q.map (tensorTotalMap X (𝟙 (sheafHomComplex X J I).obj) f) ≫
          DerivedCategory.Q.map (compositionMap X K J I)) := by
      rw [← CategoryTheory.Functor.map_comp, ← compositionMapOfModels]
      infer_instance
    have h : IsIso (derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj J) (DerivedCategory.Q.obj I) ≫
          (Hd.homComparison K I).hom) := IsIso.of_isIso_fac_left hmodel
    exact IsIso.of_isIso_comp_right _ (Hd.homComparison K I).hom

/-- Let `J` and `I` be K-injective, `H` K-flat and `f : H ⟶ SheafHom(K, J)` a quasi-isomorphism. The
composition morphism is an isomorphism if and only if `compositionMapOfModels` is a
quasi-isomorphism. -/
theorem isIso_derivedSheafHomComposition_iff_quasiIso_ofModels
    [J.IsKInjective] [I.IsKInjective]
    (hH : DCAG.SheafOfModules.IsKFlat X.O H)
    (f : H ⟶ (sheafHomComplex X K J).obj) (hf : IsIso (DerivedCategory.Q.map f)) :
    IsIso (derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj J) (DerivedCategory.Q.obj I)) ↔
      QuasiIso (compositionMapOfModels X K J I f) := by
  rw [isIso_derivedSheafHomComposition_iff_isIso_Q_map X T Hd K J I H hH f hf,
    DerivedCategory.isIso_Q_map_iff_quasiIso]

end Models

/-- The invertibility of the composition morphism depends only on the isomorphism classes of the
three objects. -/
theorem isIso_derivedSheafHomComposition_of_iso
    (T : DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X) (Hd : DerivedInternalHom.{u, d} X)
    {K K' L L' M M' :
      DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (eK : K ≅ K') (eL : L ≅ L') (eM : M ≅ M')
    (h : IsIso (derivedSheafHomComposition X T Hd K L M)) :
    IsIso (derivedSheafHomComposition X T Hd K' L' M') := by
  have hM : IsIso (derivedSheafHomComposition X T Hd K L M') := by
    have := h
    have := isIso_derivedSheafHomMap_of_isIso X Hd (𝟙 K) eM.hom
    have := isIso_derivedSheafHomMap_of_isIso X Hd (𝟙 L) eM.hom
    have := isIso_derivedTensorMap X T (derivedSheafHomMap X Hd (𝟙 L) eM.hom)
      (𝟙 ((Hd.hom.obj (op K)).obj L))
    exact IsIso.of_isIso_fac_left
      (derivedSheafHomComposition_natural_target X T Hd K L eM.hom).symm
  have hK : IsIso (derivedSheafHomComposition X T Hd K' L M') := by
    have := hM
    have := isIso_derivedSheafHomMap_of_isIso X Hd eK.inv (𝟙 M')
    have := isIso_derivedSheafHomMap_of_isIso X Hd eK.inv (𝟙 L)
    have := isIso_derivedTensorMap X T (𝟙 ((Hd.hom.obj (op L)).obj M'))
      (derivedSheafHomMap X Hd eK.inv (𝟙 L))
    exact IsIso.of_isIso_fac_left
      (derivedSheafHomComposition_natural_source X T Hd eK.inv L M').symm
  have := hK
  have := isIso_derivedSheafHomMap_of_isIso X Hd eL.hom (𝟙 M')
  have := isIso_derivedTensorMap X T (derivedSheafHomMap X Hd eL.hom (𝟙 M'))
    (𝟙 ((Hd.hom.obj (op K')).obj L))
  have := isIso_derivedSheafHomMap_of_isIso X Hd (𝟙 K') eL.hom
  have := isIso_derivedTensorMap X T (𝟙 ((Hd.hom.obj (op L')).obj M'))
    (derivedSheafHomMap X Hd (𝟙 K') eL.hom)
  exact IsIso.of_isIso_fac_left
    (derivedSheafHomComposition_dinatural_middle X T Hd K' eL.hom M')

/-- Let `E`, `J`, `I` represent `K`, `L`, `M`, with `J` and `I` K-injective, and let
`H ⟶ SheafHom(E, J)` be a quasi-isomorphism from a K-flat complex. If `compositionMapOfModels` is a
quasi-isomorphism, then the composition morphism is an isomorphism. -/
theorem isIso_derivedSheafHomComposition_of_quasiIso_ofModels
    (E J I H : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    [J.IsKInjective] [I.IsKInjective]
    (hH : DCAG.SheafOfModules.IsKFlat X.O H)
    (f : H ⟶ (sheafHomComplex X E J).obj) (hf : IsIso (DerivedCategory.Q.map f))
    (eE : DerivedCategory.Q.obj E ≅ K) (eJ : DerivedCategory.Q.obj J ≅ L)
    (eI : DerivedCategory.Q.obj I ≅ M)
    (hq : QuasiIso (compositionMapOfModels X E J I f)) :
    IsIso (derivedSheafHomComposition X T Hd K L M) :=
  isIso_derivedSheafHomComposition_of_iso X T Hd eE eJ eI
    ((isIso_derivedSheafHomComposition_iff_quasiIso_ofModels X T Hd E J I H hH f hf).2 hq)

/-- Let `E`, `J`, `I` represent `K`, `L`, `M`, with `J` and `I` K-injective, and let
`H ⟶ SheafHom(E, J)` be a quasi-isomorphism from a K-flat complex. If `compositionMapOfModels` is a
quasi-isomorphism on the members of a covering of the site, then the composition morphism is an
isomorphism. -/
theorem isIso_derivedSheafHomComposition_of_coversTop
    [∀ V : X.C, HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}]
    [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E J I H : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    [J.IsKInjective] [I.IsKInjective]
    (hH : DCAG.SheafOfModules.IsKFlat X.O H)
    (f : H ⟶ (sheafHomComplex X E J).obj) (hf : IsIso (DerivedCategory.Q.map f))
    (eE : DerivedCategory.Q.obj E ≅ K) (eJ : DerivedCategory.Q.obj J ≅ L)
    (eI : DerivedCategory.Q.obj I ≅ M)
    {ι : Type*} {V : ι → X.C} (hV : X.J.CoversTop V)
    (hloc : ∀ i, QuasiIso (restrictComplexMap X (V i) (compositionMapOfModels X E J I f))) :
    IsIso (derivedSheafHomComposition X T Hd K L M) :=
  isIso_derivedSheafHomComposition_of_quasiIso_ofModels X T Hd E J I H K L M hH f hf eE eJ eI
    (DCAG.SheafOfModules.quasiIso_of_coversTop hV _ hloc)

end AlgebraicGeometry.RingedSite

end
