/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonalPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonalStrictlyPerfect
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeRestriction
public import Preliminaries.CohomologyOnSites.KFlat.RestrictionToSlice
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice

/-!
# The map `K ⊗ R𝓗om(M, L) ⟶ R𝓗om(M, K ⊗ L)` for perfect `M`

Let `X` be a ringed site and `K`, `L`, `M` complexes of modules on it.  If `M` is perfect, then the
canonical map `K ⊗ R𝓗om(M, L) ⟶ R𝓗om(M, K ⊗ L)` of [Stacks, Tag 0BYS] is an isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.restrictComplexMap_derivedTensorHomMapOfModels_comp_complexMap`:
  the map on complexes is compatible with restriction to an object of the site.
* `AlgebraicGeometry.RingedSite.isIso_derivedTensorHomDiagonal_of_isPerfect`: the statement,
  [Stacks, Tag 0ATN], part (1).

## References

* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 0BYS](https://stacks.math.columbia.edu/tag/0BYS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]

section Kit

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- For an isomorphism `e : B ≅ B'` and a map `g : B ⟶ C` of complexes, `𝓗om(M, g)` is `𝓗om(M, e)`
followed by `𝓗om(M, e⁻¹ ≫ g)`. -/
theorem homMap_id_factor_iso
    (M B B' C : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (e : B ≅ B') (g : B ⟶ C) :
    homMap X (𝟙 M) g = homMap X (𝟙 M) e.hom ≫ homMap X (𝟙 M) (e.inv ≫ g) := by
  rw [homMap_comp, Category.comp_id, Iso.hom_inv_id_assoc]

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The tensor product of a complex with an isomorphism of complexes is an isomorphism. -/
theorem isIso_tensorTotalMap_id_iso
    (A B B' : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (e : B ≅ B') : IsIso (tensorTotalMap X (𝟙 A) e.hom) :=
  isIso_tensorTotalMap X (𝟙 A) e.hom

end Kit

section Slice

variable (U : X.C)
    {A I N J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

/-- If `r = a ≫ b`, `b ≫ c = c' ≫ d`, `d = e ≫ d'` and `a ≫ c' ≫ e = t ≫ s ≫ w`, then
`r ≫ c = t ≫ s ≫ w ≫ d'`. -/
private theorem comp_eq_of_chain {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : C}
    {r : x₀ ⟶ x₂} {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {c' : x₁ ⟶ x₄} {d : x₄ ⟶ x₃}
    {e : x₄ ⟶ x₅} {d' : x₅ ⟶ x₃} {t : x₀ ⟶ x₆} {s : x₆ ⟶ x₇} {w : x₇ ⟶ x₅} (h₁ : r = a ≫ b)
    (h₂ : b ≫ c = c' ≫ d) (h₃ : d = e ≫ d') (h₄ : a ≫ c' ≫ e = t ≫ s ≫ w) :
    r ≫ c = t ≫ s ≫ w ≫ d' := by
  rw [h₁, Category.assoc, h₂, h₃, ← reassoc_of% h₄]

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The map `Tot(A ⊗ 𝓗om(N, I)) ⟶ 𝓗om(N, J)` of [Stacks, Tag 0BYR] is compatible with restriction
to the site over `U`. -/
theorem restrictComplexMap_derivedTensorHomMapOfModels_comp_complexMap
    [I.IsKInjective] [J.IsKInjective] (q : tensorTotal X A I ⟶ J) :
    restrictComplexMap X U (derivedTensorHomMapOfModels X (N := N) q) ≫
        (sheafHomRestrictionComplexIso X U N J).hom =
      (tensorTotalOverIso X U A (sheafHomComplex X N I).obj).hom ≫
        tensorTotalMap (X.over U) (𝟙 (restrictComplex X A U))
            ((sheafHomRestrictionComplexIso X U N I).hom) ≫
          derivedTensorHomMapOfModels (X.over U) (N := restrictComplex X N U)
            ((tensorTotalOverIso X U A I).inv ≫ restrictComplexMap X U q) :=
  comp_eq_of_chain (Functor.map_comp _ (tensorHomInterchange X A I N) (homMap X (𝟙 N) q))
    ((sheafHomRestrictionComplexIso_natural X U (𝟙 N) q).trans
      (congrArg (fun f ↦ (sheafHomRestrictionComplexIso X U N (tensorTotal X A I)).hom ≫
        homMap (X.over U) f (restrictComplexMap X U q))
        (CategoryTheory.Functor.map_id _ N)))
    (homMap_id_factor_iso (X.over U) (restrictComplex X N U) _ _ _
      (tensorTotalOverIso X U A I) (restrictComplexMap X U q))
    (tensorHomInterchange_restrict_square X U A I N)

omit [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The restriction to the site over `U` of a K-injective complex is K-injective. -/
theorem isKInjective_restrictComplex (I : CochainComplex
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) [I.IsKInjective] :
    (show CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ from
      restrictComplex X I U).IsKInjective :=
  DCAG.Cohomology.Localization.isKInjective_over X.J
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U I

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The map `𝓗om(N, J)|_U ⟶ 𝓗om(N|_U, J|_U)` of complexes is an isomorphism. -/
theorem isIso_complexMap_derivedHomRestriction (N J : CochainComplex
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    IsIso ((sheafHomRestrictionComplexIso X U N J).hom) :=
  Iso.isIso_hom _

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The tensor product of `A|_U` with the map `𝓗om(N, I)|_U ⟶ 𝓗om(N|_U, I|_U)` is an isomorphism. -/
theorem isIso_tensorTotalMap_complexMap (A N I : CochainComplex
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    IsIso (tensorTotalMap (X.over U) (𝟙 (restrictComplex X A U))
      ((sheafHomRestrictionComplexIso X U N I).hom)) :=
  isIso_tensorTotalMap_id_iso (X.over U) (restrictComplex X A U) _ _
    (@asIso _ _ _ _ ((sheafHomRestrictionComplexIso X U N I).hom)
      (isIso_complexMap_derivedHomRestriction X U N I))

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- For a quasi-isomorphism `q : Tot(A ⊗ I) ⟶ J`, the map `Tot(A|_U ⊗ I|_U) ⟶ J|_U` is an
isomorphism in the derived category. -/
theorem isIso_Q_map_tensorTotalOverIso_inv_comp (q : tensorTotal X A I ⟶ J) [QuasiIso q] :
    IsIso (DerivedCategory.Q.map
      ((tensorTotalOverIso X U A I).inv ≫ restrictComplexMap X U q)) := by
  have : IsIso (DerivedCategory.Q.map (restrictComplexMap X U q)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  exact (congrArg IsIso (DerivedCategory.Q.map_comp _ _)).mpr
    (IsIso.comp_isIso' (DerivedCategory.Q.mapIso (tensorTotalOverIso X U A I)).isIso_inv this)

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- Let `A` be K-flat over `U`, let `I` and `J` be K-injective, and let the restriction of `N` to
`U` be quasi-isomorphic to a strictly perfect complex.  Then the map `Tot(A|_U ⊗ 𝓗om(N|_U, I|_U)) ⟶
𝓗om(N|_U, J|_U)` is a quasi-isomorphism. -/
private theorem quasiIso_derivedTensorHomMapOfModels_over_of_isStrictlyPerfect
    [I.IsKInjective] [J.IsKInjective]
    (hA : letI : HasSheafify (X.over U).J AddCommGrpCat.{u} :=
            inferInstanceAs (HasSheafify (X.J.over U) AddCommGrpCat.{u})
          letI : (X.over U).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
            inferInstanceAs ((X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u})
          DCAG.SheafOfModules.IsKFlat (X.over U).O (restrictComplex X A U))
    (q : tensorTotal X A I ⟶ J) [QuasiIso q]
    {P : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) P)
    (qP : P ⟶ restrictComplex X N U) (hqP : QuasiIso qP) :
    haveI := isKInjective_restrictComplex X U I
    haveI := isKInjective_restrictComplex X U J
    QuasiIso (derivedTensorHomMapOfModels (X.over U) (N := restrictComplex X N U)
      ((tensorTotalOverIso X U A I).inv ≫ restrictComplexMap X U q)) := by
  have hQqP : IsIso (DerivedCategory.Q.map qP) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hqP
  have := isKInjective_restrictComplex X U I
  have := isKInjective_restrictComplex X U J
  let _ : HasSheafify (X.over U).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasSheafify (X.J.over U) AddCommGrpCat.{u})
  let _ : (X.over U).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u})
  exact (isIso_derivedTensorHomDiagonal_iff_quasiIso_ofModels (X.over U)
    (DerivedCategory.Q.obj (restrictComplex X A U))
    (DerivedCategory.Q.obj (restrictComplex X I U))
    (DerivedCategory.Q.obj (restrictComplex X N U))
    hA (Iso.refl _) (Iso.refl _) (Iso.refl _) _
    (isIso_Q_map_tensorTotalOverIso_inv_comp X U q)).1
      (isIso_derivedTensorHomDiagonal_of_isFiniteFreeSummand (X.over U) _ _ _
        (@asIso _ _ _ _ (DerivedCategory.Q.map qP) hQqP) hP.bounded
        (fun i ↦ IsDirectSummandOfFiniteFree.isFiniteFreeSummand (X.over U)
          (hP.termDirectSummand i)))

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- Let `A` be K-flat over `U`, let `I` and `J` be K-injective, and let the restriction of `N` to
`U` be quasi-isomorphic to a strictly perfect complex.  Then the restriction to `U` of the map
`Tot(A ⊗ 𝓗om(N, I)) ⟶ 𝓗om(N, J)` is a quasi-isomorphism. -/
theorem quasiIso_restrictComplexMap_derivedTensorHomMapOfModels_of_isStrictlyPerfect
    [I.IsKInjective] [J.IsKInjective]
    (hA : letI : HasSheafify (X.over U).J AddCommGrpCat.{u} :=
            inferInstanceAs (HasSheafify (X.J.over U) AddCommGrpCat.{u})
          letI : (X.over U).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
            inferInstanceAs ((X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u})
          DCAG.SheafOfModules.IsKFlat (X.over U).O (restrictComplex X A U))
    (q : tensorTotal X A I ⟶ J) [QuasiIso q]
    {P : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) P)
    (qP : P ⟶ restrictComplex X N U) (hqP : QuasiIso qP) :
    QuasiIso (restrictComplexMap X U (derivedTensorHomMapOfModels X (N := N) q)) := by
  have := isKInjective_restrictComplex X U I
  have := isKInjective_restrictComplex X U J
  have hin := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (quasiIso_derivedTensorHomMapOfModels_over_of_isStrictlyPerfect X U hA q hP qP hqP)
  have hfac : DerivedCategory.Q.map (restrictComplexMap X U
          (derivedTensorHomMapOfModels X (N := N) q)) ≫
        DerivedCategory.Q.map ((sheafHomRestrictionComplexIso X U N J).hom) =
      DerivedCategory.Q.map (tensorTotalOverIso X U A (sheafHomComplex X N I).obj).hom ≫
        DerivedCategory.Q.map (tensorTotalMap (X.over U) (𝟙 (restrictComplex X A U))
            ((sheafHomRestrictionComplexIso X U N I).hom)) ≫
          DerivedCategory.Q.map (derivedTensorHomMapOfModels (X.over U)
            (N := restrictComplex X N U) ((tensorTotalOverIso X U A I).inv ≫
              restrictComplexMap X U q)) :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg DerivedCategory.Q.map
      (restrictComplexMap_derivedTensorHomMapOfModels_comp_complexMap X U q)).trans
        ((Functor.map_comp _ _ _).trans
          (congrArg (fun z ↦ DerivedCategory.Q.map
            (tensorTotalOverIso X U A (sheafHomComplex X N I).obj).hom ≫ z)
            (Functor.map_comp _ _ _))))
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 (@IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _
    (@Functor.map_isIso _ _ _ _ _ _ _ _ (isIso_complexMap_derivedHomRestriction X U N J))
    (IsIso.comp_isIso' (DerivedCategory.Q.mapIso
        (tensorTotalOverIso X U A (sheafHomComplex X N I).obj)).isIso_hom
      (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _
        (isIso_tensorTotalMap_complexMap X U A N I)) hin)) hfac)

end Slice

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- **Stacks Project, Tag 0ATN, part (1).** For complexes `K`, `L` and `M` on a ringed site with
`M` perfect, the map `K ⊗ R𝓗om(M, L) ⟶ R𝓗om(M, K ⊗ L)` is an isomorphism. -/
@[stacks 0ATN "part (1)"]
theorem isIso_derivedTensorHomDiagonal_of_isPerfect
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hM : X.IsPerfect M) :
    IsIso (derivedTensorHomDiagonal X K L M) := by
  obtain ⟨N, hN, ⟨eN⟩⟩ := hM
  obtain ⟨Kidx, V, hV, hP⟩ := exists_coversTop_isStrictlyPerfect_of_isPerfectComplex X N hN
  obtain ⟨A, fA, hAkf, hAflat, hAq, hAepi, hArestr⟩ :=
    DCAG.SheafOfModules.KFlatRestriction.exists_kFlatResolution_restriction_forall X.O
      (kFlatModel X K)
  have hfA : IsIso (DerivedCategory.Q.map fA) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hAq
  refine isIso_derivedTensorHomDiagonal_of_coversTop X K L M hAkf
    (asIso (DerivedCategory.Q.map fA) ≪≫ kFlatModelIso X K) (kInjectiveModelIso X L) eN
    ((kInjectiveAugmentation X).app (tensorTotal X A (kInjectiveModel X L))) ?_ hV ?_
  · exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  · intro i
    obtain ⟨P, hPsp, qP, hqP⟩ := hP i
    exact quasiIso_restrictComplexMap_derivedTensorHomMapOfModels_of_isStrictlyPerfect X (V i)
      (hArestr (V i)) _ hPsp qP hqP

end AlgebraicGeometry.RingedSite

end
