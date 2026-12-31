/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonalPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPerfect
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomBoundedBelow
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CoveringApproximations
public import Preliminaries.CohomologyOnSites.Slice.HomologyLocalityPerDegree
public import Preliminaries.CohomologyOnSites.Slice.RestrictionBoundedBelow
public import Preliminaries.CohomologyOnSites.TorAmplitude.Restriction
public import Preliminaries.CohomologyOnSites.TorAmplitude.BoundedBelowTensor
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# The map `K ⊗ R𝓗om(M, L) ⟶ R𝓗om(M, K ⊗ L)` for pseudo-coherent `M`

Let `K`, `L` and `M` be complexes of modules on a ringed site.  If `M` is pseudo-coherent, `L` is
bounded below and `K` has finite Tor dimension, then the canonical map `K ⊗ R𝓗om(M, L) ⟶ R𝓗om(M, K
⊗ L)` of [Stacks, Tag 0BYS] is an isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_homologyMap_derivedTensorHomDiagonal_of_approximation`: the
  map is an isomorphism on cohomology in low degrees, if `M` is approximated by a complex of
  summands of free modules.
* `AlgebraicGeometry.RingedSite.isIso_derivedTensorHomDiagonal_of_isPseudoCoherent`: the statement,
  [Stacks, Tag 0ATN], part (3).

## References

* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 0BYS](https://stacks.math.columbia.edu/tag/0BYS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

/-- In a distinguished triangle whose first object has no cohomology below degree `n`, the second
map is an isomorphism on cohomology below degree `n - 1`. -/
private theorem isIso_homologyMap_mor₂_of_isGE₁ {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C)) (i n : ℤ) (hGE : T.obj₁.IsGE n)
    (hi : i < n - 1) :
    IsIso ((DerivedCategory.homologyFunctor C i).map T.mor₂) := by
  have := hGE
  have hsh : (T.obj₁⟦(1 : ℤ)⟧).IsGE (n - 1) :=
    DerivedCategory.TStructure.t.isGE_shift T.obj₁ n 1 (n - 1) (by lia)
  exact DerivedCategory.isIso_homologyMap_mor₁_of_isGE₃ T.rotate (rot_of_distTriang _ hT)
    i (n - 1) hsh hi

/-- The cohomology of the image of a map of complexes in the derived category is that of the map.
-/
private theorem homologyFunctor_Q_map_square {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (g : K ⟶ L) (n : ℤ) :
    (DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map g) ≫
        ((DerivedCategory.homologyFunctorFactors C n).app L).hom =
      ((DerivedCategory.homologyFunctorFactors C n).app K).hom ≫
        HomologicalComplex.homologyMap g n := by
  simpa only [Iso.app_hom] using DerivedCategory.homologyFunctorFactors_hom_naturality g n

/-- If a map of complexes is an isomorphism on `Hⁿ`, then so is its image in the derived category.
-/
private theorem isIso_homologyFunctor_Q_map_of_isIso {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (g : K ⟶ L) (n : ℤ)
    (h : IsIso (HomologicalComplex.homologyMap g n)) :
    IsIso ((DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map g)) := by
  have hc : IsIso ((DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map g) ≫
      ((DerivedCategory.homologyFunctorFactors C n).app L).hom) := by
    rw [homologyFunctor_Q_map_square]
    exact IsIso.comp_isIso' (Iso.isIso_hom _) h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
    ((DerivedCategory.homologyFunctorFactors C n).app L).hom (Iso.isIso_hom _) hc

/-- If a map of complexes is surjective on `Hⁿ`, then so is its image in the derived category. -/
private theorem epi_homologyFunctor_Q_map_of_epi {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (g : K ⟶ L) (n : ℤ)
    (h : Epi (HomologicalComplex.homologyMap g n)) :
    Epi ((DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map g)) := by
  have hc : Epi ((DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map g) ≫
      ((DerivedCategory.homologyFunctorFactors C n).app L).hom) := by
    rw [homologyFunctor_Q_map_square]
    exact epi_comp' inferInstance h
  exact (epi_comp_iff_of_isIso _
    ((DerivedCategory.homologyFunctorFactors C n).app L).hom).1 hc

/-- If the image of a map of complexes in the derived category is an isomorphism on `Hⁿ`, then so
is the map. -/
private theorem isIso_homologyMap_of_isIso_homologyFunctor_Q_map {C : Type*} [Category C]
    [Abelian C] [HasDerivedCategory C] {K L : CochainComplex C ℤ} (g : K ⟶ L) (n : ℤ)
    (h : IsIso ((DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map g))) :
    IsIso (HomologicalComplex.homologyMap g n) := by
  have hc : IsIso (((DerivedCategory.homologyFunctorFactors C n).app K).hom ≫
      HomologicalComplex.homologyMap g n) := by
    rw [← homologyFunctor_Q_map_square]
    exact IsIso.comp_isIso' h (Iso.isIso_hom _)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    ((DerivedCategory.homologyFunctorFactors C n).app K).hom _ (Iso.isIso_hom _) hc

section RangeComparison

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]

omit [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)] in
/-- Let `α : N ⟶ M` be an isomorphism on cohomology above degree `m` and surjective in degree `m`,
and let `L` have no cohomology below `b`.  Then `R𝓗om(M, L) ⟶ R𝓗om(N, L)` is an isomorphism on `Hⁿ`
for `n < b - m`. -/
private theorem isIso_homologyMap_derivedSheafHom_of_approximation
    {N M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (α : N ⟶ M) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i → IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) i).map α))
    (hepi : Epi ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) m).map α))
    (L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (b n : ℤ) (hLGE : L.IsGE b) (hn : n < b - m) :
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) n).map
      (((derivedSheafHomBifunctor X).map α.op).app L)) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle α
  have hZ : Z.IsLE (m - 1) :=
    DerivedCategory.triangle_obj₃_isLE_of_approximation _ hT m hiso hepi
  obtain ⟨δ, hT'⟩ := exists_distinguished_derivedSheafHom X L (Triangle.mk α g h) hT
  exact isIso_homologyMap_mor₂_of_isGE₁ _ hT' n (b - (m - 1))
    (isGE_derivedSheafHom X Z L (m - 1) b hZ hLGE) (by lia)

/-- Let `α : N ⟶ M` be an isomorphism on cohomology above degree `m` and surjective in degree `m`,
let `L` have no cohomology below `b` and let `K` have Tor amplitude in `[a, ∞)`.  Then `K ⊗ R𝓗om(M,
L) ⟶ K ⊗ R𝓗om(N, L)` is an isomorphism on `Hⁿ` for `n < a + b - m`. -/
private theorem isIso_homologyMap_tensor_derivedSheafHom_of_approximation
    {N M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (α : N ⟶ M) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i → IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) i).map α))
    (hepi : Epi ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) m).map α))
    (K L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (a b n : ℤ)
    (hKamp : DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K a)
    (hLGE : L.IsGE b) (hn : n < a + b - m) :
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) n).map
      (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).map
        (((derivedSheafHomBifunctor X).map α.op).app L))) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle α
  have hZ : Z.IsLE (m - 1) :=
    DerivedCategory.triangle_obj₃_isLE_of_approximation _ hT m hiso hepi
  obtain ⟨δ, hT'⟩ := exists_distinguished_derivedSheafHom X L (Triangle.mk α g h) hT
  exact isIso_homologyMap_mor₂_of_isGE₁ _
    (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).map_distinguished _ hT') n
    (a + (b - (m - 1)))
    (DCAG.SheafOfModules.DerivedTensorProduct.isGE_tensor_of_hasTorAmplitudeGE _ K _ a
      (b - (m - 1)) hKamp (isGE_derivedSheafHom X Z L (m - 1) b hZ hLGE)) (by lia)

/-- Let `P` be a bounded complex of direct summands of finite free modules and `α : P ⟶ M` an
isomorphism on cohomology above degree `m` and surjective in degree `m`.  Let `K` have Tor
amplitude in `[a, ∞)` and let `L` have no cohomology below `b`.  Then `K ⊗ R𝓗om(M, L) ⟶ R𝓗om(M, K ⊗
L)` is an isomorphism on `Hⁿ` for `n < a + b - m`. -/
public theorem isIso_homologyMap_derivedTensorHomDiagonal_of_approximation
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {NP : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hPbdd : {i : ℤ | ¬ IsZero (NP.X i)}.Finite)
    (hPterm : ∀ i, IsFiniteFreeSummand X (NP.X i))
    (α : DerivedCategory.Q.obj NP ⟶ M) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i →
      IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) i).map α))
    (hepi : Epi ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) m).map α))
    (a b n : ℤ)
    (hKamp : DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K a)
    (hLGE : L.IsGE b) (hn : n < a + b - m) :
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) n).map
      (derivedTensorHomDiagonal X K L M)) := by
  have hKL : (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L).IsGE
      (a + b) :=
    DCAG.SheafOfModules.DerivedTensorProduct.isGE_tensor_of_hasTorAmplitudeGE _ K L a b
      hKamp hLGE
  have hu := isIso_homologyMap_tensor_derivedSheafHom_of_approximation X α m hiso hepi K L a b n
    hKamp hLGE hn
  have hv := isIso_homologyMap_derivedSheafHom_of_approximation X α m hiso hepi
    (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) (a + b) n hKL (by lia)
  have hdP : IsIso (derivedTensorHomDiagonal X K L (DerivedCategory.Q.obj NP)) :=
    isIso_derivedTensorHomDiagonal_of_isFiniteFreeSummand X K L _ (Iso.refl _) hPbdd hPterm
  have heq := congrArg
    (DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) n).map
    (derivedTensorHomDiagonal_natural_hom X K L α)
  rw [Functor.map_comp, Functor.map_comp] at heq
  exact IsIso.of_isIso_fac_right (hh := IsIso.comp_isIso' hu (Functor.map_isIso _ _)) heq.symm

end RangeComparison

section Assembly

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- The statement `isIso_homologyMap_restrictComplexMap_of_approximation` for the map
`Tot(A|_U ⊗ 𝓗om(N|_U, I|_U)) ⟶ 𝓗om(N|_U, J|_U)`. -/
private theorem isIso_homologyMap_derivedTensorHomMapOfModels_over_of_approximation
    (U : X.C)
    {A I N J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective] [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat (X.over U).O (restrictComplex X A U))
    (q : tensorTotal X A I ⟶ J) [QuasiIso q]
    {P : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) P)
    (α : P ⟶ restrictComplex X N U) (m : ℤ)
    (hiso : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hepi : Epi (HomologicalComplex.homologyMap α m))
    (a b n : ℤ)
    (hKamp : DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U))
      (DerivedCategory.Q.obj (restrictComplex X A U)) a)
    (hLGE : (DerivedCategory.Q.obj (restrictComplex X I U)).IsGE b)
    (hn : n < a + b - m) :
    haveI := isKInjective_restrictComplex X U I
    haveI := isKInjective_restrictComplex X U J
    IsIso (HomologicalComplex.homologyMap (derivedTensorHomMapOfModels (X.over U)
      (N := restrictComplex X N U)
      ((tensorTotalOverIso X U A I).inv ≫ restrictComplexMap X U q)) n) := by
  have := isKInjective_restrictComplex X U I
  have := isKInjective_restrictComplex X U J
  have hdiag : IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) n).map
      (derivedTensorHomDiagonal (X.over U)
        (DerivedCategory.Q.obj (restrictComplex X A U))
        (DerivedCategory.Q.obj (restrictComplex X I U))
        (DerivedCategory.Q.obj (restrictComplex X N U)))) :=
    isIso_homologyMap_derivedTensorHomDiagonal_of_approximation (X.over U) _ _ _
      hP.bounded (fun i ↦ IsDirectSummandOfFiniteFree.isFiniteFreeSummand (X.over U)
        (hP.termDirectSummand i)) (DerivedCategory.Q.map α) m
      (fun i hi ↦ isIso_homologyFunctor_Q_map_of_isIso α i (hiso i hi))
      (epi_homologyFunctor_Q_map_of_epi α m hepi) a b n hKamp hLGE hn
  refine isIso_homologyMap_of_isIso_homologyFunctor_Q_map _ n ?_
  rw [← derivedTensorHomDiagonal_eq_ofModels (X.over U)
    (DerivedCategory.Q.obj (restrictComplex X A U))
    (DerivedCategory.Q.obj (restrictComplex X I U))
    (DerivedCategory.Q.obj (restrictComplex X N U))
    hA (Iso.refl _) (Iso.refl _) (Iso.refl _) _
    (isIso_Q_map_tensorTotalOverIso_inv_comp X U q)]
  rw [Functor.map_comp, Functor.map_comp]
  have := hdiag
  infer_instance

/-- Let `A` be K-flat over `U` with Tor amplitude in `[a, ∞)`, let `I` and `J` be K-injective and
`I` without cohomology below `b`, and let `α : P ⟶ N|_U` be a map from a strictly perfect complex
that is an isomorphism on cohomology above degree `m` and surjective in degree `m`.  Then the
restriction to `U` of the map `Tot(A ⊗ 𝓗om(N, I)) ⟶ 𝓗om(N, J)` of [Stacks, Tag 0BYR] is an
isomorphism on `Hⁿ` for `n < a + b - m`. -/
public theorem isIso_homologyMap_restrictComplexMap_of_approximation
    (U : X.C)
    {A I N J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective] [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat (X.over U).O (restrictComplex X A U))
    (q : tensorTotal X A I ⟶ J) [QuasiIso q]
    {P : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) P)
    (α : P ⟶ restrictComplex X N U) (m : ℤ)
    (hiso : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hepi : Epi (HomologicalComplex.homologyMap α m))
    (a b n : ℤ)
    (hKamp : DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U))
      (DerivedCategory.Q.obj (restrictComplex X A U)) a)
    (hLGE : (DerivedCategory.Q.obj (restrictComplex X I U)).IsGE b)
    (hn : n < a + b - m) :
    IsIso (HomologicalComplex.homologyMap
      (restrictComplexMap X U (derivedTensorHomMapOfModels X (N := N) q)) n) := by
  have := isKInjective_restrictComplex X U I
  have := isKInjective_restrictComplex X U J
  have := isIso_complexMap_derivedHomRestriction X U N J
  have htt := isIso_tensorTotalMap_complexMap X U A N I
  have hD := isIso_homologyMap_derivedTensorHomMapOfModels_over_of_approximation X U hA q hP α m
    hiso hepi a b n hKamp hLGE hn
  have hfac := restrictComplexMap_derivedTensorHomMapOfModels_comp_complexMap X U (N := N) q
  refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_
    (((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      (congrArg (HomologicalComplex.homologyMap · n) hfac)).trans
      ((HomologicalComplex.homologyMap_comp _ _ n).trans
        (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n))))
  · exact (HomologicalComplex.homologyFunctor _ _ n).map_isIso _
  · exact IsIso.comp_isIso' (Iso.isIso_hom ((HomologicalComplex.homologyFunctor _ _ n).mapIso
      (tensorTotalOverIso X U A (sheafHomComplex X N I).obj)))
      (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _
        (HomologicalComplex.homologyFunctor _ _ n) _ htt) hD)

/-- If the complex `A` represents an object of Tor amplitude in `[a, ∞)`, then so does its
restriction to the site over `U`. -/
private theorem hasTorAmplitudeGE_restrictComplex (U : X.C)
    (A : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    {K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))} {a : ℤ}
    (hK : DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K a)
    (e : DerivedCategory.Q.obj A ≅ K) :
    DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U))
      (DerivedCategory.Q.obj (restrictComplex X A U)) a := by
  have : PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U) :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits U
  have : PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U) :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits U
  exact (DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeGE_derivedRestriction
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) U
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U)) K a hK).of_iso
      (restrictModelIso X U e)

/-- Let `M` be pseudo-coherent, `L` bounded below and `K` of Tor amplitude in `[a, ∞)`.  Then the
map `K ⊗ R𝓗om(M, L) ⟶ R𝓗om(M, K ⊗ L)` is an isomorphism.  This is [Stacks, Tag 0ATN], part (3),
under a weaker assumption on `K`. -/
public theorem isIso_derivedTensorHomDiagonal_of_isPseudoCoherent_of_hasTorAmplitudeGE
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (a : ℤ)
    (hM : X.IsPseudoCoherent M)
    (hL : DerivedCategoryB.IsBoundedBelow L)
    (hK : DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K a) :
    IsIso (derivedTensorHomDiagonal X K L M) := by
  classical
  obtain ⟨N, hN, ⟨eN⟩⟩ := hM
  obtain ⟨A, fA, hAkf, hAflat, hAq, hAepi, hArestr⟩ :=
    DCAG.SheafOfModules.KFlatRestriction.exists_kFlatResolution_restriction_forall X.O
      (kFlatModel X K)
  have hfA : IsIso (DerivedCategory.Q.map fA) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hAq
  obtain ⟨b, hb⟩ := hL
  have hLGE : L.IsGE b := (DerivedCategory.isGE_iff L b).mpr hb
  have hIGE : (DerivedCategory.Q.obj (kInjectiveModel X L)).IsGE b := by
    have := hLGE
    exact DerivedCategory.TStructure.t.isGE_of_iso (kInjectiveModelIso X L).symm b
  have hq : IsIso (DerivedCategory.Q.map ((kInjectiveAugmentation X).app
      (tensorTotal X A (kInjectiveModel X L)))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  rw [isIso_derivedTensorHomDiagonal_iff_quasiIso_ofModels X K L M hAkf
    (asIso (DerivedCategory.Q.map fA) ≪≫ kFlatModelIso X K) (kInjectiveModelIso X L) eN
    ((kInjectiveAugmentation X).app (tensorTotal X A (kInjectiveModel X L))) hq]
  choose κ V hV hPdata using fun n ↦
    exists_coversTop_isStrictlyPerfect_of_isPseudoCoherentComplexFrom X N (a + b - n - 1)
      (hN (a + b - n - 1))
  refine DCAG.SheafOfModules.quasiIso_of_coversTop_degreewise hV _ ?_
  intro n k
  obtain ⟨P, hP, α, hiso, hepi⟩ := hPdata n k
  exact isIso_homologyMap_restrictComplexMap_of_approximation X (V n k) (hArestr (V n k)) _ hP α
    (a + b - n - 1) hiso hepi a b n
    (hasTorAmplitudeGE_restrictComplex X (V n k) _ hK
      (asIso (DerivedCategory.Q.map fA) ≪≫ kFlatModelIso X K))
    (isGE_Q_obj_restrictComplex X (V n k) _ b hIGE) (by lia)

/-- **Stacks Project, Tag 0ATN, part (3).** Let `K`, `L` and `M` be complexes on a ringed site,
with `M` pseudo-coherent, `L` bounded below and `K` of finite Tor dimension.  Then the map `K ⊗
R𝓗om(M, L) ⟶ R𝓗om(M, K ⊗ L)` is an isomorphism. -/
@[stacks 0ATN "part (3)"]
public theorem isIso_derivedTensorHomDiagonal_of_isPseudoCoherent
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hM : X.IsPseudoCoherent M)
    (hL : DerivedCategoryB.IsBoundedBelow L)
    (hK : DCAG.SheafOfModules.DerivedTensorProduct.HasFiniteTorDimension
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K) :
    IsIso (derivedTensorHomDiagonal X K L M) := by
  obtain ⟨a, b₀, hab, hamp⟩ :=
    (DCAG.SheafOfModules.DerivedTensorProduct.hasFiniteTorDimension_iff _ K).1 hK
  exact isIso_derivedTensorHomDiagonal_of_isPseudoCoherent_of_hasTorAmplitudeGE X K L M a hM hL
    (DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeGE_of_hasTorAmplitude _ _ a b₀
      hamp)

end Assembly

end AlgebraicGeometry.RingedSite

end
