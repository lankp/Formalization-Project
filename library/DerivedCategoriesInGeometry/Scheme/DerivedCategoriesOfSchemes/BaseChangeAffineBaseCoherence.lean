/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeAffineBaseCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeAffineBaseReduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectionFormulaInterchanged
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardUnitBaseChange
public import Preliminaries.CohomologyOfSheaves.Adjunction.BaseChangeProjectionFormulaCoherence
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMapAsMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbedding

/-!
# Derived base change over affine bases and the transposed square

For a cartesian square of schemes

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `f` quasi-compact and quasi-separated and `S`, `S'` affine, and `K` a complex on `X` with
quasi-coherent cohomology, the derived base change map `Lg^*Rf_*K ⟶ Rf'_*L(g')^*K` ([Stacks, Tag
08HY]) is invertible if the one of the transposed square is invertible at `𝒪_{S'}[0]`.

## Main definitions

* `AlgebraicGeometry.unitTrivialization`: the isomorphism `Lf^*(𝒪_S[0]) ⊗ᴸ K ⟶ K`.

## Main results

* `DCAG.AffineProjectionFormula.tensorComparisonCompatible_symm`: the compatibility of the four
  tensor comparisons around a square is symmetric in the two ways around it.
* `DCAG.CategoryTheory.BaseChange.map_congr`, `DCAG.CategoryTheory.BaseChange.isIso_map_of_iso`: the
  base change map of a square of adjunctions, for other identifications and for isomorphic objects.
* `AlgebraicGeometry.isIso_adjunctionTensorMap_of_quasicoherent`: the projection formula for
  complexes with quasi-coherent cohomology.
* `AlgebraicGeometry.isIso_derivedBaseChangeMap_of_isIso_transposedUnitBaseChange`: the base change
  map at `K` is invertible if the one of the transposed square at `𝒪_{S'}[0]` is.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward
  derivedAdjunction)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open DCAG.Cohomology.DerivedProjectionFormula (isIso_pullbackTensorComparison_app
  pullbackTensorComparison projectionFormulaMap singleUnit)
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

universe v₁ v₂ u₁ u₂ u

/-! ### The compatibility of four tensor comparisons is symmetric -/

namespace DCAG.AffineProjectionFormula

section Symmetry

/-- Let `t : P ≅ Q` be an isomorphism of functors into a category with a bifunctor `B`.  If a
morphism `P Z ⟶ B(P M, P N)` corresponds to `Q Z ⟶ B(Q M, Q N)` under `t`, then the second
corresponds to the first under `t⁻¹`. -/
private theorem bifunctor_conjugate_symm {C : Type u₁} {D : Type u₂} [Category.{v₁} C]
    [Category.{v₂} D] (B : D × D ⥤ D) {P Q : C ⥤ D} (t : P ≅ Q) {M N Z : C} {W W' : D}
    (a : P.obj Z ⟶ W) (b : W ⟶ B.obj (P.obj M, P.obj N))
    (c : Q.obj Z ⟶ W') (d : W' ⟶ B.obj (Q.obj M, Q.obj N))
    (h : a ≫ b ≫ B.map (t.hom.app M ×ₘ t.hom.app N) = t.hom.app Z ≫ c ≫ d) :
    c ≫ d ≫ B.map (t.inv.app M ×ₘ t.inv.app N) = t.inv.app Z ≫ a ≫ b := by
  have h2 : c ≫ d = t.inv.app Z ≫ a ≫ b ≫ B.map (t.hom.app M ×ₘ t.hom.app N) := by
    simp [h]
  rw [reassoc_of% h2, DCAG.CategoryTheory.BaseChange.bifunctorSplitBoth, t.hom_inv_id_app,
    t.hom_inv_id_app, DCAG.CategoryTheory.BaseChange.bifunctorMapProdId, Category.comp_id]

variable {A₀ : Type u₁} {B₀ : Type u₂} {A₀' : Type u₁} {B₀' : Type u₂}

/-- **The compatibility of the four tensor comparisons around a square is symmetric in the two
ways around the square.** -/
theorem tensorComparisonCompatible_symm {S₀ T₀ S₀' T₀' : Type*}
    [Category S₀] [Category T₀] [Category S₀'] [Category T₀']
    {Lf : S₀ ⥤ T₀} {Lf' : S₀' ⥤ T₀'} {Lg : S₀ ⥤ S₀'} {Lg' : T₀ ⥤ T₀'} {Lc : S₀ ⥤ T₀'}
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (A : S₀ × S₀ ⥤ S₀) (A' : S₀' × S₀' ⥤ S₀') (B : T₀ × T₀ ⥤ T₀) (B' : T₀' × T₀' ⥤ T₀')
    (αf : A ⋙ Lf ⟶ Lf.prod Lf ⋙ B) (αf' : A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ B')
    (αg : A ⋙ Lg ⟶ Lg.prod Lg ⋙ A') (αg' : B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ B')
    (M N : S₀) (h : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' M N) :
    TensorComparisonCompatible ef eg A B A' B' αg αg' αf αf' M N :=
  bifunctor_conjugate_symm B' (squareCompositeIso eg ef)
    (Lf'.map (αg.app (M, N))) (αf'.app (Lg.obj M, Lg.obj N))
    (Lg'.map (αf.app (M, N))) (αg'.app (Lf.obj M, Lf.obj N)) h

end Symmetry

end DCAG.AffineProjectionFormula

/-! ### The base change map of a square of adjunctions, transported -/

namespace DCAG.CategoryTheory.BaseChange

section Transport

variable {A : Type*} {B : Type*} {A' : Type*} {B' : Type*}
  [Category A] [Category B] [Category A'] [Category B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B ⥤ B'}

/-- **The base change map depends on the two identifications `eg`, `ef` only through
`eg.hom ≫ ef.inv`.** -/
theorem map_congr {Lc Lc' : A ⥤ B'} (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (eg' : Lg ⋙ Lf' ≅ Lc') (ef' : Lf ⋙ Lg' ≅ Lc')
    (h : eg.hom ≫ ef.inv = eg'.hom ≫ ef'.inv) (K : B) :
    map adjf adjf' eg ef K = map adjf adjf' eg' ef' K := by
  rw [map, map, twoSquare, twoSquare, pullbackComparison, pullbackComparison, h]

/-- If `K ≅ L` and the base change map at `L` is invertible, then so is the one at `K`. -/
theorem isIso_map_of_iso {Lc : A ⥤ B'} (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc) {K L : B} (u : K ≅ L)
    (h : IsIso (map adjf adjf' eg ef L)) : IsIso (map adjf adjf' eg ef K) := by
  have : IsIso (map adjf adjf' eg ef K ≫ Rf'.map (Lg'.map u.hom)) := by
    rw [← map_naturality adjf adjf' eg ef u.hom]
    infer_instance
  exact IsIso.of_isIso_comp_right (map adjf adjf' eg ef K) (Rf'.map (Lg'.map u.hom))

end Transport

end DCAG.CategoryTheory.BaseChange

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### The projection formula -/

/-- **The projection formula** [Stacks, Tag 08EU].  For a quasi-compact and quasi-separated
morphism `h : W ⟶ Y` and complexes `E` on `W` and `A` on `Y` with quasi-coherent cohomology, the
projection formula map of the adjunction `Lh^* ⊣ Rh_*` is invertible. -/
theorem isIso_adjunctionTensorMap_of_quasicoherent {W Y : Scheme.{u}} (h : W ⟶ Y)
    [QuasiCompact h] [QuasiSeparated h]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)))
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) j).obj E).IsQuasicoherent)
    (A : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hA : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) j).obj A).IsQuasicoherent) :
    IsIso (CategoryTheory.adjunctionTensorMap (derivedAdjunction h.toLRSHom.toShHom)
      (Functor.uncurry.obj (derivedTensorProductFunctor Y.toRingedSpace.sheaf))
      (Functor.uncurry.obj (derivedTensorProductFunctor W.toRingedSpace.sheaf))
      (pullbackTensorComparison h.toLRSHom.toShHom) E A) := by
  rw [← DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_eq]
  exact DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_quasiCoherent
    h E hE A hA

/-! ### The trivialization by the structure sheaf -/

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- **The morphism `Lf^*(𝒪_S[0]) ⊗ᴸ K ⟶ K`**: the isomorphism `Lf^*(𝒪_S[0]) ≅ 𝒪_X[0]` in the first
factor, followed by the left unitor. -/
def unitTrivialization (f : X ⟶ S)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    (Functor.uncurry.obj (derivedTensorProductFunctor X.toRingedSpace.sheaf)).obj
        ((derivedPullback f.toLRSHom.toShHom).obj (singleUnit S.toRingedSpace), K) ⟶ K :=
  (Functor.uncurry.obj (derivedTensorProductFunctor X.toRingedSpace.sheaf)).map
      (((DCAG.RingedSpace.derivedPullbackSingleUnitIso f.toLRSHom.toShHom).hom ×ₘ 𝟙 K :
        (((derivedPullback f.toLRSHom.toShHom).obj (singleUnit S.toRingedSpace), K) : _ × _) ⟶
          (singleUnit X.toRingedSpace, K))) ≫
    (DCAG.RingedSpace.derivedTensorLeftUnitIso X.toRingedSpace K).hom

/-- The morphism `Lf^*(𝒪_S[0]) ⊗ᴸ K ⟶ K` is invertible. -/
theorem isIso_unitTrivialization (f : X ⟶ S)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    IsIso (unitTrivialization f K) := by
  rw [unitTrivialization]
  exact IsIso.comp_isIso' (DCAG.CategoryTheory.BaseChange.isIso_bifunctor_map_left
    (Functor.uncurry.obj (derivedTensorProductFunctor X.toRingedSpace.sheaf))
    (DCAG.RingedSpace.derivedPullbackSingleUnitIso f.toLRSHom.toShHom).hom
    (DCAG.RingedSpace.derivedPullbackSingleUnitIso f.toLRSHom.toShHom).isIso_hom K)
    (DCAG.RingedSpace.derivedTensorLeftUnitIso X.toRingedSpace K).isIso_hom

/-! ### The base change map of the transposed square -/

/-- The derived base change map of the transposed square is the base change map of the square of
derived adjunctions in which `g` is vertical. -/
theorem transposedDerivedBaseChangeMap_eq
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (W : DerivedCategory (SheafOfModules.{u} (structureSheafRing S'.toRingedSpace))) :
    DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap f'.toLRSHom.toShHom
        g'.toLRSHom.toShHom g.toLRSHom.toShHom f.toLRSHom.toShHom sq.symm W =
      DCAG.CategoryTheory.BaseChange.map
        (derivedAdjunction g.toLRSHom.toShHom) (derivedAdjunction g'.toLRSHom.toShHom)
        (derivedPullbackCompIsoCanonical g'.toLRSHom.toShHom f.toLRSHom.toShHom)
        (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g'.toLRSHom.toShHom
          f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq) W := by
  rw [DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_eq_map]
  refine DCAG.CategoryTheory.BaseChange.map_congr _ _ _ _ _ _ ?_ W
  simp only [DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft, Iso.trans_hom,
    Iso.trans_inv, Category.assoc, eqToIso.hom, eqToIso.inv]

/-- If the derived base change map of the transposed square is invertible at `𝒪_{S'}[0]`, then the
base change map of the square of derived adjunctions with `g` vertical is invertible at
`Lg^*(𝒪_S[0])`. -/
theorem isIso_map_derivedPullback_singleUnit_of_isIso_transposed
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (h : IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap f'.toLRSHom.toShHom
      g'.toLRSHom.toShHom g.toLRSHom.toShHom f.toLRSHom.toShHom sq.symm
      (singleUnit S'.toRingedSpace))) :
    IsIso (DCAG.CategoryTheory.BaseChange.map
      (derivedAdjunction g.toLRSHom.toShHom) (derivedAdjunction g'.toLRSHom.toShHom)
      (derivedPullbackCompIsoCanonical g'.toLRSHom.toShHom f.toLRSHom.toShHom)
      (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq)
      ((derivedPullback g.toLRSHom.toShHom).obj (singleUnit S.toRingedSpace))) := by
  refine DCAG.CategoryTheory.BaseChange.isIso_map_of_iso _ _ _ _
    (DCAG.RingedSpace.derivedPullbackSingleUnitIso g.toLRSHom.toShHom) ?_
  rwa [← transposedDerivedBaseChangeMap_eq sq]

/-! ### Invertibility of the derived base change map -/

/-- In a commutative square of schemes, the comparisons of derived pullback with `⊗ᴸ` along `g`,
`g'`, `f`, `f'` are compatible. -/
private theorem tensorComparisonCompatible_derivedPullback
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (M N : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.toRingedSpace))) :
    DCAG.AffineProjectionFormula.TensorComparisonCompatible
      (derivedPullbackCompIsoCanonical g'.toLRSHom.toShHom f.toLRSHom.toShHom)
      (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq)
      (Functor.uncurry.obj (derivedTensorProductFunctor S.toRingedSpace.sheaf))
      (Functor.uncurry.obj (derivedTensorProductFunctor X.toRingedSpace.sheaf))
      (Functor.uncurry.obj (derivedTensorProductFunctor S'.toRingedSpace.sheaf))
      (Functor.uncurry.obj (derivedTensorProductFunctor X'.toRingedSpace.sheaf))
      (pullbackTensorComparison g.toLRSHom.toShHom)
      (pullbackTensorComparison g'.toLRSHom.toShHom)
      (pullbackTensorComparison f.toLRSHom.toShHom)
      (pullbackTensorComparison f'.toLRSHom.toShHom) M N :=
  DCAG.AffineProjectionFormula.tensorComparisonCompatible_symm _ _ _ _ _ _ _ _ _ _ M N
    (DCAG.Cohomology.DerivedProjectionFormula.tensorComparisonCompatible_of_comparisonSquare
      _ _ _ _ _ _ _ _
      (DCAG.Cohomology.DerivedRelativeCupProduct.derivedPullbackTensorIso_comparison_square
        g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq)
      M N)

/-- The complex `𝒪_S[0]` has quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_singleUnit (S : Scheme.{u}) (j : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing S.toRingedSpace)) j).obj
      (singleUnit S.toRingedSpace)).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isQuasicoherent_homology_singleFunctor_obj
    0 _ (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit S) j

/-- Let the square be cartesian with `f` quasi-compact and quasi-separated and `S`, `S'` affine,
and let `K` on `X` have quasi-coherent cohomology.  If the base change map of the transposed
square of derived adjunctions is invertible at `Lg^*(𝒪_S[0])`, then `Rg_*` of the derived base
change map at `K` is invertible. -/
theorem isIso_derivedPushforward_map_derivedBaseChangeMap_of_isIso_unitBaseChange
    [IsAffine S] [IsAffine S'] (hsq : IsPullback g' f' f g)
    (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj K).IsQuasicoherent)
    (hθ : IsIso (DCAG.CategoryTheory.BaseChange.map
      (derivedAdjunction g.toLRSHom.toShHom) (derivedAdjunction g'.toLRSHom.toShHom)
      (derivedPullbackCompIsoCanonical g'.toLRSHom.toShHom f.toLRSHom.toShHom)
      (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq)
      ((derivedPullback g.toLRSHom.toShHom).obj (singleUnit S.toRingedSpace)))) :
    IsIso ((derivedPushforward g.toLRSHom.toShHom).map
      (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq K)) := by
  have : IsAffineHom g := isAffineHom_of_isAffine g
  have : IsAffineHom g' := isAffineHom_of_isPullback_right hsq
  have : QuasiCompact f' := MorphismProperty.of_isPullback (P := @QuasiCompact) hsq hqc
  have : QuasiSeparated f' := MorphismProperty.of_isPullback (P := @QuasiSeparated) hsq hqs
  have hJ := isQuasicoherent_homology_singleUnit S
  have hLgJ := DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel g _ hJ
  have hRfK := isQuasicoherent_homologyFunctor_derivedPushforward f K hK
  have hLf'LgJ := DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel f' _ hLgJ
  have hsqc := tensorComparisonCompatible_derivedPullback (g' := g') (f' := f') (f := f) (g := g) sq
  rw [DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_eq_map]
  exact DCAG.CategoryTheory.BaseChange.isIso_pushforward_map_of_isIso_adjunctionTensorMapRight
    (derivedAdjunction f.toLRSHom.toShHom) (derivedAdjunction f'.toLRSHom.toShHom)
    (derivedAdjunction g.toLRSHom.toShHom) (derivedAdjunction g'.toLRSHom.toShHom)
    _ _ _ _ _ _ _ _ _ _
    (singleUnit S.toRingedSpace) K (unitTrivialization f K)
    (isIso_unitTrivialization f K)
    (isIso_adjunctionTensorMapRight_of_quasicoherent f hqc hqs K (singleUnit S.toRingedSpace)
      hK hJ)
    (isIso_pullbackTensorComparison_app f.toLRSHom.toShHom _)
    (isIso_pullbackTensorComparison_app g.toLRSHom.toShHom _)
    (isIso_pullbackTensorComparison_app g'.toLRSHom.toShHom _)
    (isIso_pullbackTensorComparison_app g'.toLRSHom.toShHom _)
    (isIso_adjunctionTensorMap_of_quasicoherent g _ hLgJ _ hRfK)
    (isIso_adjunctionTensorMap_of_quasicoherent g' _ hLf'LgJ _
      (DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel f _ hRfK))
    (isIso_adjunctionTensorMap_of_quasicoherent g' _ hLf'LgJ _ hK)
    hθ
    (hsqc _ _) (hsqc _ _)
    (isIso_adjunctionTensorMapRight_of_quasicoherent f hqc hqs K _ hK
      (isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom g _ hLgJ))

/-- Let the square be cartesian with `f` quasi-compact and quasi-separated and `S`, `S'` affine,
and let `K` on `X` have quasi-coherent cohomology.  If the base change map of the transposed
square of derived adjunctions is invertible at `Lg^*(𝒪_S[0])`, then the derived base change map at
`K` is invertible. -/
theorem isIso_derivedBaseChangeMap_of_isIso_unitBaseChange
    [IsAffine S] [IsAffine S'] (hsq : IsPullback g' f' f g)
    (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj K).IsQuasicoherent)
    (hθ : IsIso (DCAG.CategoryTheory.BaseChange.map
      (derivedAdjunction g.toLRSHom.toShHom) (derivedAdjunction g'.toLRSHom.toShHom)
      (derivedPullbackCompIsoCanonical g'.toLRSHom.toShHom f.toLRSHom.toShHom)
      (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq)
      ((derivedPullback g.toLRSHom.toShHom).obj (singleUnit S.toRingedSpace)))) :
    IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g'.toLRSHom.toShHom
      f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq K) :=
  isIso_derivedBaseChangeMap_of_isIso_derivedPushforward_map hsq hqc hqs sq K hK
    (isIso_derivedPushforward_map_derivedBaseChangeMap_of_isIso_unitBaseChange hsq hqc hqs sq K hK
      hθ)

/-- **Derived base change over affine bases from the transposed square.**  Let the square be
cartesian with `f` quasi-compact and quasi-separated and `S`, `S'` affine, and let `K` on `X` have
quasi-coherent cohomology.  If the derived base change map of the transposed square is invertible at
`𝒪_{S'}[0]`, then the derived base change map `Lg^*Rf_*K ⟶ Rf'_*L(g')^*K` is invertible (compare
[Stacks, Tag 08IB]). -/
theorem isIso_derivedBaseChangeMap_of_isIso_transposedUnitBaseChange
    [IsAffine S] [IsAffine S'] (hsq : IsPullback g' f' f g)
    (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj K).IsQuasicoherent)
    (hunit : IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap
      f'.toLRSHom.toShHom g'.toLRSHom.toShHom g.toLRSHom.toShHom f.toLRSHom.toShHom sq.symm
      (singleUnit S'.toRingedSpace))) :
    IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g'.toLRSHom.toShHom
      f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq K) :=
  isIso_derivedBaseChangeMap_of_isIso_unitBaseChange hsq hqc hqs sq K hK
    (isIso_map_derivedPullback_singleUnit_of_isIso_transposed sq hunit)

end AlgebraicGeometry

end
