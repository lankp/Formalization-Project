/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedBidual
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeQuasiIso
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexCompositionComparison
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
import Preliminaries.Tags.StacksAttribute

/-!
# The evaluation morphism of derived internal Homs is an isomorphism locally

Let `(C, O)` be a ringed site and `K`, `L`, `M` objects of `D(O)`. The evaluation morphism
`RSheafHom(L, M) ⊗^L_O K ⟶ RSheafHom(RSheafHom(K, L), M)` is an isomorphism if the evaluation
morphism of internal Hom complexes is a quasi-isomorphism over each member of a family of objects
that covers the final object.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_iff_quasiIso_ofModels`: the
  evaluation morphism is an isomorphism if and only if that of the complexes of a K-flat
  representative of `K` and K-injective ones of `L` and `M` is a quasi-isomorphism.
* `AlgebraicGeometry.RingedSite.quasiIso_restrictComplexMap_evaluationMap`: the restriction of the
  evaluation morphism of complexes to `U` is a quasi-isomorphism if that over `U` is.
* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_of_coversTop`: the local criterion.
* `AlgebraicGeometry.RingedSite.isIso_derivedBidual_iff`: `K ⟶ (K^∨)^∨` is an isomorphism if and
  only if the evaluation morphism for `L = M = O` is.

## References

* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u

namespace AlgebraicGeometry.RingedSite

section Kit

variable (Y : RingedSite.{u, u, u})

/-- The morphism of internal Hom complexes of two isomorphisms is an isomorphism. -/
theorem isIso_homMap
    {K K' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ}
    (k : K' ⟶ K) (m : M ⟶ M') [IsIso k] [IsIso m] : IsIso (homMap Y k m) := by
  refine ⟨homMap Y (inv k) (inv m), ?_, ?_⟩
  · rw [homMap_comp, IsIso.inv_hom_id, IsIso.hom_inv_id, homMap_id]
  · rw [homMap_comp, IsIso.hom_inv_id, IsIso.inv_hom_id, homMap_id]

/-- If two opposite sides of a commutative square are isomorphisms, then one of the other sides is
an isomorphism if and only if the other is. -/
private lemma isIso_iff_of_square {D : Type*} [Category D] {P₁ P₂ P₃ P₄ : D}
    {f : P₁ ⟶ P₂} {v : P₂ ⟶ P₄} {uu : P₁ ⟶ P₃} {g : P₃ ⟶ P₄} [IsIso uu] [IsIso v]
    (h : f ≫ v = uu ≫ g) : IsIso f ↔ IsIso g := by
  rw [← isIso_comp_right_iff f v, h, isIso_comp_left_iff]

end Kit

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]

section Maps

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X) (Hd : DerivedInternalHom X)
variable
  {A₁ A₂ B₁ B₂ : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The morphism of derived internal Homs of two isomorphisms is an isomorphism. -/
theorem isIso_derivedSheafHomMap (a : A₂ ⟶ A₁) (b : B₁ ⟶ B₂) [IsIso a] [IsIso b] :
    IsIso (derivedSheafHomMap X Hd a b) := by
  refine ⟨derivedSheafHomMap X Hd (inv a) (inv b), ?_, ?_⟩
  · rw [derivedSheafHomMap_comp, IsIso.inv_hom_id, IsIso.hom_inv_id, derivedSheafHomMap_id]
  · rw [derivedSheafHomMap_comp, IsIso.hom_inv_id, IsIso.inv_hom_id, derivedSheafHomMap_id]

end Maps

section Models

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X) (Hd : DerivedInternalHom X)

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Let `A` be a K-flat complex that represents `K`, and `B`, `C` K-injective complexes that
represent `L` and `M`. The evaluation morphism
`RSheafHom(L, M) ⊗^L_O K ⟶ RSheafHom(RSheafHom(K, L), M)` is an isomorphism if and only if the
evaluation morphism of internal Hom complexes of `A`, `B`, `C` is a quasi-isomorphism. -/
theorem isIso_derivedSheafHomEvaluation_iff_quasiIso_ofModels
    (K L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    {A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [B.IsKInjective] [C.IsKInjective]
    (eA : DerivedCategory.Q.obj A ≅ K) (eB : DerivedCategory.Q.obj B ≅ L)
    (eC : DerivedCategory.Q.obj C ≅ M) :
    IsIso (derivedSheafHomEvaluation X T Hd K L M) ↔ QuasiIso (evaluationMap X A B C) := by
  have : IsIso (derivedSheafHomMap X Hd eB.inv eC.hom) :=
    isIso_derivedSheafHomMap X Hd eB.inv eC.hom
  have : IsIso (derivedSheafHomMap X Hd eA.hom eB.inv) :=
    isIso_derivedSheafHomMap X Hd eA.hom eB.inv
  have : IsIso (derivedTensorMap X T (derivedSheafHomMap X Hd eB.inv eC.hom) eA.hom) :=
    isIso_derivedTensorMap X T _ _
  have : IsIso (derivedSheafHomMap X Hd
      (derivedSheafHomMap X Hd eA.hom eB.inv) eC.hom) :=
    isIso_derivedSheafHomMap X Hd _ _
  have htransport : IsIso (derivedSheafHomEvaluation X T Hd (DerivedCategory.Q.obj A)
        (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj C)) ↔
      IsIso (derivedSheafHomEvaluation X T Hd K L M) :=
    isIso_iff_of_square
      (derivedSheafHomEvaluation_natural X T Hd eA.hom eB.inv eC.hom).symm
  have hmodel : IsIso (derivedSheafHomEvaluation X T Hd (DerivedCategory.Q.obj A)
        (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj C)) ↔
      IsIso (DerivedCategory.Q.map (evaluationMap X A B C)) :=
    isIso_iff_of_square (derivedSheafHomEvaluation_model X T Hd A B C hA)
  exact htransport.symm.trans (hmodel.trans (DerivedCategory.isIso_Q_map_iff_quasiIso _ _))

end Models

section Slice

private theorem quasiIso_of_comp_eq {D ι : Type*} [Category* D] [HasZeroMorphisms D]
    [CategoryWithHomology D] {c : ComplexShape ι} {A A' B B' K L : HomologicalComplex D c}
    (i : A' ≅ A) (j : B ≅ B') {f : A ⟶ B} {t : A' ⟶ K} {e : K ⟶ L} {s : L ⟶ B'}
    (h : i.hom ≫ f ≫ j.hom = t ≫ e ≫ s) (ht : IsIso t) (hs : IsIso s) (he : QuasiIso e) :
    QuasiIso f := by
  rw [← quasiIso_iff_comp_right f j.hom, ← quasiIso_iff_comp_left i.hom, h]
  infer_instance

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The restriction to the site over `U` of the evaluation morphism of internal Hom complexes is a
quasi-isomorphism if the evaluation morphism of the restricted complexes is. -/
theorem quasiIso_restrictComplexMap_evaluationMap (U : X.C)
    (A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (h : QuasiIso (evaluationMap (X.over U) (restrictComplex X A U) (restrictComplex X B U)
      (restrictComplex X C U))) :
    QuasiIso (restrictComplexMap X U (evaluationMap X A B C)) := by
  have (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
      IsIso (C := CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ)
        (sheafHomRestrictionComplexIso X U A B).hom :=
    (sheafHomRestrictionComplexIso X U A B).isIso_hom
  have (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
      IsIso (C := CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ)
        (𝟙 (restrictComplex X A U)) := IsIso.id _
  exact quasiIso_of_comp_eq (tensorTotalOverIso X U (sheafHomComplex X B C).obj A).symm
    (sheafHomRestrictionComplexIso X U (sheafHomComplex X A B).obj C)
    (evaluationMap_restrict_square X U A B C) (isIso_tensorTotalMap _ _ _) (isIso_homMap _ _ _) h

end Slice

section Locality

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X) (Hd : DerivedInternalHom X)

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Let `V i` be a family of objects that covers the final object, `A` a K-flat complex that
represents `K`, and `B`, `C` K-injective complexes that represent `L` and `M`. If the evaluation
morphism of the restrictions of `A`, `B`, `C` to each `V i` is a quasi-isomorphism, then
`RSheafHom(L, M) ⊗^L_O K ⟶ RSheafHom(RSheafHom(K, L), M)` is an isomorphism. -/
@[stacks 08JJ "the local step for the evaluation morphism"]
theorem isIso_derivedSheafHomEvaluation_of_coversTop
    (K L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    {A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [B.IsKInjective] [C.IsKInjective]
    (eA : DerivedCategory.Q.obj A ≅ K) (eB : DerivedCategory.Q.obj B ≅ L)
    (eC : DerivedCategory.Q.obj C ≅ M)
    {ι : Type*} {V : ι → X.C} (hV : X.J.CoversTop V)
    (h : ∀ i, QuasiIso (evaluationMap (X.over (V i)) (restrictComplex X A (V i))
      (restrictComplex X B (V i)) (restrictComplex X C (V i)))) :
    IsIso (derivedSheafHomEvaluation X T Hd K L M) :=
  (isIso_derivedSheafHomEvaluation_iff_quasiIso_ofModels X T Hd K L M hA eA eB eC).2
    (DCAG.SheafOfModules.quasiIso_of_coversTop hV _
      fun i ↦ quasiIso_restrictComplexMap_evaluationMap X (V i) A B C (h i))

end Locality

section Bidual

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X)

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The morphism `K ⟶ (K^∨)^∨` is an isomorphism if and only if the evaluation morphism
`RSheafHom(O, O) ⊗^L_O K ⟶ RSheafHom(RSheafHom(K, O), O)` is. -/
theorem isIso_derivedBidual_iff
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    IsIso (derivedBidual X T K) ↔
      IsIso (derivedSheafHomEvaluation X T (derivedInternalHomOfBifunctor X) K
        (derivedStructureSheaf X) (derivedStructureSheaf X)) := by
  have : IsIso ((T.tensor.map
      (derivedStructureSheafHomIso X (derivedStructureSheaf X)).inv).app K) :=
    NatIso.isIso_app_of_isIso
      (T.tensor.map (derivedStructureSheafHomIso X (derivedStructureSheaf X)).inv) K
  exact (isIso_comp_left_iff
      (DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso X
        T.toRingedSiteDerivedTensorProduct K).inv _).trans
    (isIso_comp_left_iff
      ((T.tensor.map (derivedStructureSheafHomIso X (derivedStructureSheaf X)).inv).app K) _)

end Bidual

end AlgebraicGeometry.RingedSite

end
