/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomComparisonTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomModels

/-!
# The derived internal Hom into a K-injective complex and changes of the complexes

Let `X` be a ringed site. For a complex `N` and a K-injective complex `J` the object
`RSheafHom(N, J)` is the class of the complex `SheafHom(N, J)`. This file describes the class of
`SheafHom(N, q)` for a morphism `q : C ⟶ J`, and the changes of the representing complexes.

## Main results

* `AlgebraicGeometry.RingedSite.Q_map_homMap_augmentation_comp_comparison`: the class of
  `SheafHom(N, q)` in terms of the morphism that `q` induces on `RSheafHom`.
* `AlgebraicGeometry.RingedSite.Q_map_homMap_congr_of_isKInjective`: the class of `SheafHom(N, q)`
  depends only on the class of `q`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomObjectsModelIso_comparison_naturality_right` and
  `AlgebraicGeometry.RingedSite.derivedSheafHomObjectsModelIso_comparison_naturality_source`: the
  isomorphism of `RSheafHom(M, L)` with the class of `SheafHom(N, I)` and changes of `I` and `N`.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.SheafOfModules.Tensor Opposite

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-- Let `q : C ⟶ J` be a morphism into a K-injective complex and let `I(C)` be the chosen
K-injective resolution. The composite
`SheafHom(N, C) ⟶ SheafHom(N, I(C)) ≅ RSheafHom(N, C) ⟶ RSheafHom(N, J) ≅ SheafHom(N, J)` is the
class of `SheafHom(N, q)`. -/
theorem Q_map_homMap_augmentation_comp_comparison
    (N C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : C ⟶ J) :
    DerivedCategory.Q.map (homMap X (𝟙 N) ((kInjectiveAugmentation X).app C)) ≫
        (derivedSheafHomResolutionComparison X N C).inv ≫
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj N))).map
          (DerivedCategory.Q.map q) ≫
        (derivedSheafHomComparison X N J).hom =
      DerivedCategory.Q.map (homMap X (𝟙 N) q) := by
  have hnat := derivedSheafHomResolutionComparison_naturality X (𝟙 N) q
  rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at hnat
  have hnat' : (derivedSheafHomResolutionComparison X N C).inv ≫
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj N))).map
        (DerivedCategory.Q.map q) ≫
      (derivedSheafHomResolutionComparison X N J).hom =
        DerivedCategory.Q.map
          (homMap X (𝟙 N) ((kInjectiveResolution X).map q)) := by
    rw [hnat, Iso.inv_hom_id_assoc]
  have haug : (kInjectiveAugmentation X).app C ≫ (kInjectiveResolution X).map q =
      q ≫ (kInjectiveAugmentation X).app J := by
    simpa using ((kInjectiveAugmentation X).naturality q).symm
  dsimp only [derivedSheafHomComparison, Iso.trans_hom, Iso.symm_hom, asIso_inv]
  rw [← cancel_mono (DerivedCategory.Q.map
    (homMap X (𝟙 N) ((kInjectiveAugmentation X).app J)))]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hnat', ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    homMap_comp, homMap_comp, Category.id_comp, haug]

/-- Let `i : I ⟶ I'` be a morphism of K-injective complexes that represent `L`, compatible with the
representing isomorphisms. Then `SheafHom(N, i)` is compatible with the isomorphisms of
`RSheafHom(M, L)` with `SheafHom(N, I)` and `SheafHom(N, I')`. -/
theorem derivedSheafHomObjectsModelIso_comparison_naturality_right
    {L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {I I' N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [I'.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L) (eI' : DerivedCategory.Q.obj I' ≅ L)
    (eN : DerivedCategory.Q.obj N ≅ M) (i : I ⟶ I')
    (hi : DerivedCategory.Q.map i = eI.hom ≫ eI'.inv) :
    (derivedSheafHomObjectsModelIso X eN eI).hom ≫
        (derivedSheafHomComparison X N I).hom ≫
        DerivedCategory.Q.map (homMap X (𝟙 N) i) =
      (derivedSheafHomObjectsModelIso X eN eI').hom ≫
        (derivedSheafHomComparison X N I').hom := by
  simpa [derivedSheafHomModelIso] using
    (derivedSheafHomModelIso_hom_naturality X eN eN eI eI' (𝟙 M) (𝟙 L) (𝟙 N) i (by simp)
      (by simpa using hi)).symm

/-- For morphisms `q` and `q'` into a K-injective complex that are equal in `D(O)`, the morphisms
`SheafHom(N, q)` and `SheafHom(N, q')` are equal in `D(O)`. -/
theorem Q_map_homMap_congr_of_isKInjective
    (N C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    {q q' : C ⟶ J} (h : DerivedCategory.Q.map q = DerivedCategory.Q.map q') :
    DerivedCategory.Q.map (homMap X (𝟙 N) q) =
      DerivedCategory.Q.map (homMap X (𝟙 N) q') := by
  rw [← Q_map_homMap_augmentation_comp_comparison X N C q,
    ← Q_map_homMap_augmentation_comp_comparison X N C q', h]

/-- Let `n : N₁ ⟶ N` be a morphism of complexes that represent `M`, compatible with the representing
isomorphisms. Then `RSheafHom(M, Z) ≅ RSheafHom(N, Z) ⟶ RSheafHom(N₁, Z)` is the isomorphism
`RSheafHom(M, Z) ≅ RSheafHom(N₁, Z)`. -/
theorem derivedSheafHomBifunctor_map_op_comp
    {M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {N N₁ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (eN : DerivedCategory.Q.obj N ≅ M) (eN₁ : DerivedCategory.Q.obj N₁ ≅ M) (n : N₁ ⟶ N)
    (hn : DerivedCategory.Q.map n = eN₁.hom ≫ eN.inv)
    (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).map eN.op.hom).app Z ≫
        ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map n).op).app Z =
      ((derivedSheafHomBifunctor X).map eN₁.op.hom).app Z := by
  rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp]
  congr 2
  rw [Iso.op_hom, Iso.op_hom, ← op_comp, hn, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Let `n : N₁ ⟶ N` be a morphism of complexes that represent `M`, compatible with the representing
isomorphisms. Then `SheafHom(n, I)` is compatible with the isomorphisms of `RSheafHom(M, L)` with
`SheafHom(N, I)` and `SheafHom(N₁, I)`. -/
theorem derivedSheafHomObjectsModelIso_comparison_naturality_source
    {L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {I N N₁ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L) (eN : DerivedCategory.Q.obj N ≅ M)
    (eN₁ : DerivedCategory.Q.obj N₁ ≅ M) (n : N₁ ⟶ N)
    (hn : DerivedCategory.Q.map n = eN₁.hom ≫ eN.inv) :
    (derivedSheafHomObjectsModelIso X eN eI).hom ≫
        (derivedSheafHomComparison X N I).hom ≫
        DerivedCategory.Q.map (homMap X n (𝟙 I)) =
      (derivedSheafHomObjectsModelIso X eN₁ eI).hom ≫
        (derivedSheafHomComparison X N₁ I).hom := by
  simpa [derivedSheafHomModelIso] using
    (derivedSheafHomModelIso_hom_naturality X eN eN₁ eI eI (𝟙 M) (𝟙 L) n (𝟙 I) (by simpa using hn)
      (by simp)).symm

end AlgebraicGeometry.RingedSite

end
