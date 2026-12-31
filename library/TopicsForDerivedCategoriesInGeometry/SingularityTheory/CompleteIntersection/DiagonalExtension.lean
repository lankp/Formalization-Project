/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import Mathlib.Algebra.Category.Ring.Epi
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedExtensionScalarsAdjunction
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RetractBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.OperatorRestriction

/-!
# Extension of scalars of the diagonal bimodule

Let `R → S` be a homomorphism of commutative `k`-algebras.  For an object `P` of `D(R ⊗[k] R)` write
`P_S` for its derived extension of scalars to `S ⊗[k] S`.  The homomorphism `R → S` gives a morphism
`R_S → S` in `D(S ⊗[k] S)`.  If `S` is a flat epimorphism of rings over `R`, for example a
localization, it is an isomorphism, since then
$(S \otimes_k S) \otimes_{R \otimes_k R} R \cong S \otimes_R S \cong S$.  This is the localization
of the diagonal bimodule in [Lan26l, Lemma 5.2].

## Main definitions

* `DCAG.CompleteIntersection.bimoduleExtend`: the functor `P ↦ P_S`.
* `DCAG.CompleteIntersection.diagonalExtendHom`: the morphism `R_S → S`.

## Main results

* `DCAG.CompleteIntersection.isPushout_tensorSquareMap`: for an epimorphism `R → S`, the
  ring `S` is the pushout of `R ⊗[k] R → R` and `R ⊗[k] R → S ⊗[k] S`.
* `DCAG.CompleteIntersection.instIsIsoDiagonalExtendHom`: for a flat epimorphism `R → S` the
  morphism `R_S → S` is an isomorphism.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 5.2.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.ExtendScalars CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R S : Type u) [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]

/-- The homomorphism `R ⊗[k] R → S ⊗[k] S` induced by `R → S`. -/
abbrev tensorSquareMap : R ⊗[k] R →+* S ⊗[k] S :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S)
    (IsScalarTower.toAlgHom k R S)).toRingHom

/-- The derived extension of scalars `P ↦ P_S` of bimodules along `R → S`.  An abbreviation, so that
the shift of the derived extension of scalars applies. -/
abbrev bimoduleExtend : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) ⥤
    DerivedCategory (ModuleCat.{u} (S ⊗[k] S)) :=
  (totalDerivedExtensionScalars.{u, u, u} (tensorSquareMap k R S)).functor

/-- The derived extension of scalars $S \otimes^{\mathbf L}_R -$.  An abbreviation, so that the
shift of the derived extension of scalars applies. -/
abbrev derivedExtend : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  (totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor

/-- The morphism `R_S → S` of `D(S ⊗[k] S)` from the derived extension of scalars of the diagonal
bimodule `R` to the diagonal bimodule `S`, adjoint to `R → S`. -/
def diagonalExtendHom : (bimoduleExtend k R S).obj (diagonal k R) ⟶ diagonal k S :=
  (bimoduleExtend k R S).map (diagonalSquareMap k R S) ≫
    (totalDerivedExtensionScalarsAdjunction (tensorSquareMap k R S)).counit.app (diagonal k S)

/-- The morphism `diagonalExtendHom` is the extension of scalars of `R → S` followed by the counit
of the adjunction between derived extension and restriction of scalars. -/
lemma diagonalExtendHom_eq_map_comp_counit :
    diagonalExtendHom k R S = (bimoduleExtend k R S).map (diagonalSquareMap k R S) ≫
      (totalDerivedExtensionScalarsAdjunction (tensorSquareMap k R S)).counit.app
        (diagonal k S) :=
  rfl

/-- The transpose of `diagonalExtendHom` is `R → S`. -/
lemma homEquiv_diagonalExtendHom :
    (totalDerivedExtensionScalarsAdjunction (tensorSquareMap k R S)).homEquiv _ _
        (diagonalExtendHom k R S) =
      diagonalSquareMap k R S :=
  (Equiv.eq_symm_apply _).1 (Adjunction.homEquiv_counit ..).symm

/-! ### Flat epimorphisms -/

variable {R}

section Epi

private lemma pushout_inr_tmul_one (s : Limits.PushoutCocone
    (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom)
      (CommRingCat.ofHom (tensorSquareMap k R S))) (r : R) :
    s.inr.hom (algebraMap R S r ⊗ₜ[k] 1) = s.inl.hom r := by
  have h := congrArg (fun q ↦ q.hom (r ⊗ₜ[k] (1 : R))) s.condition
  refine Eq.trans ?_ (h.symm.trans (congrArg s.inl.hom (mul_one r)))
  exact congrArg (fun t ↦ s.inr.hom (algebraMap R S r ⊗ₜ[k] t)) (map_one (algebraMap R S)).symm

private lemma pushout_inr_tmul_one_eq [Epi (CommRingCat.ofHom (algebraMap R S))]
    (s : Limits.PushoutCocone
      (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom)
        (CommRingCat.ofHom (tensorSquareMap k R S))) (t : S) :
    s.inr.hom (t ⊗ₜ[k] 1) = s.inr.hom (1 ⊗ₜ[k] t) := by
  have h : CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S)
      (B := S)).toRingHom ≫ s.inr = CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k)
        (A := S) (B := S)).toRingHom ≫ s.inr := by
    rw [← cancel_epi (CommRingCat.ofHom (algebraMap R S))]
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    have h₁ := congrArg (fun q ↦ q.hom ((1 : R) ⊗ₜ[k] r)) s.condition
    refine (pushout_inr_tmul_one k S s r).trans ((congrArg s.inl.hom (one_mul r).symm).trans
      (h₁.trans ?_))
    exact congrArg (fun t ↦ s.inr.hom (t ⊗ₜ[k] algebraMap R S r)) (map_one (algebraMap R S))
  exact congrArg (fun q ↦ q.hom t) h

/-- If `R → S` is an epimorphism of rings, then `S` is the pushout of `R ⊗[k] R → R` and
`R ⊗[k] R → S ⊗[k] S`: this is $S \otimes_R S \cong S$. -/
lemma isPushout_tensorSquareMap [Epi (CommRingCat.ofHom (algebraMap R S))] :
    IsPushout (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom)
      (CommRingCat.ofHom (tensorSquareMap k R S)) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := S)).toRingHom) := by
  let i₁ : S →+* S ⊗[k] S := (Algebra.TensorProduct.includeLeft (R := k) (S := k)).toRingHom
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)⟩, ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s ↦ CommRingCat.ofHom i₁ ≫ s.inr) (fun s ↦ ?_) (fun s ↦ ?_) fun s m _ hm ↦ ?_⟩⟩
  · exact (Algebra.TensorProduct.lmul'_map (IsScalarTower.toAlgHom k R S) z).symm
  · refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    exact (pushout_inr_tmul_one k S s r).trans rfl
  · refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      have h₁ : s.inr.hom (y ⊗ₜ[k] 1) = s.inr.hom (1 ⊗ₜ[k] y) :=
        pushout_inr_tmul_one_eq k S s y
      change s.inr.hom ((x * y) ⊗ₜ[k] 1) = s.inr.hom (x ⊗ₜ[k] y)
      rw [show (x * y) ⊗ₜ[k] (1 : S) = (x ⊗ₜ[k] 1) * (y ⊗ₜ[k] 1) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one], map_mul, h₁, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · refine CommRingCat.hom_ext (RingHom.ext fun t ↦ ?_)
    have h₁ := congrArg (fun q ↦ q.hom (t ⊗ₜ[k] (1 : S))) hm
    exact (congrArg m.hom (mul_one t).symm).trans h₁

/-- If `S` is flat over `R`, the homomorphism `R ⊗[k] R → S ⊗[k] S` is flat. -/
lemma flat_tensorSquareMap [Module.Flat R S] : (tensorSquareMap k R S).Flat :=
  RingHom.Flat.tensorProductMap (f := IsScalarTower.toAlgHom k R S)
    (g := IsScalarTower.toAlgHom k R S) (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)

variable [Epi (CommRingCat.ofHom (algebraMap R S))]

variable (R) in
/-- The isomorphism $(S \otimes_k S) \otimes_{R \otimes_k R} R \cong S$ of complexes in degree
`0`. -/
def diagonalComplexExtendIso :
    (mapCochainComplex (tensorSquareMap k R S)).obj (diagonalComplex k R) ≅ diagonalComplex k S :=
  extendRetractComplexIso (isPushout_tensorSquareMap k S)

/-- Under the adjunction, the isomorphism `diagonalComplexExtendIso` is the homomorphism
`R → S`. -/
lemma unit_comp_diagonalComplexExtendIso :
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (tensorSquareMap k R S)).mapHomologicalComplex
          (ComplexShape.up ℤ)).unit.app (diagonalComplex k R) ≫
        ((tensorRestrict k R S).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (diagonalComplexExtendIso k R S).hom =
      diagonalComplexSquareMap k R S := by
  refine HomologicalComplex.from_single_hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  let j := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (diagonalModule k R)
  let r : R := diagonalModuleEquiv k R (j.hom x)
  have hx : x = singleMk (ρ := diagonalModule k R) ((diagonalModuleEquiv k R).symm r) :=
    (congrArg (fun q ↦ q x) j.hom_inv_id).symm.trans (singleMk_eq _).symm
  have h₁ := extendRetractComplexIso_hom_f_mk (isPushout_tensorSquareMap k (R := R) S) r
  have h₂ := diagonalComplexSquareMap_f_zero_singleMk k R S r
  rw [hx]
  exact (congrArg ((diagonalComplexExtendIso k R S).hom.f 0)
    (ModuleCat.ExtendScalars.unit_app_apply (tensorSquareMap k R S) _)).trans (h₁.trans h₂.symm)

/-- The diagram chase in the proof of `diagonalExtendHom_eq`. -/
private lemma diagonalExtendHom_eq_diagram {𝒟 𝒟' : Type*} [Category* 𝒟] [Category* 𝒟'] (H : 𝒟' ⥤ 𝒟)
    {X K K' : 𝒟} {L N M : 𝒟'} (η : X ⟶ H.obj L) (κ : L ⟶ N) (ε : N ⟶ M) (u : X ⟶ K)
    (c : K ⟶ H.obj N) (r : K ⟶ K') (t : X ⟶ K') (φ : H.obj M ≅ K') (q : X ⟶ H.obj M)
    (w₁ : η ≫ H.map κ = u ≫ c) (w₂ : r ≫ φ.inv = c ≫ H.map ε) (w₃ : u ≫ r = t)
    (w₄ : q ≫ φ.hom = t) : η ≫ H.map (κ ≫ ε) = q := by
  rw [H.map_comp, reassoc_of% w₁, ← w₂, reassoc_of% w₃, ← w₄, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- If `R → S` is an epimorphism of rings, the morphism from the derived extension of scalars of the
diagonal bimodule `R` to the diagonal bimodule `S` is the comparison with the termwise extension of
scalars, followed by the isomorphism of complexes `diagonalComplexExtendIso`. -/
lemma diagonalExtendHom_eq :
    diagonalExtendHom k R S = (totalDerivedExtensionScalars.{u, u, u}
        (tensorSquareMap k R S)).comparison.app (diagonalComplex k R) ≫
      DerivedCategory.Q.map (diagonalComplexExtendIso k R S).hom := by
  let adj := totalDerivedExtensionScalarsAdjunction (tensorSquareMap k R S)
  let H := tensorRestrict k R S
  have h₁ := totalDerivedExtensionScalarsAdjunction_unit_app_Q (tensorSquareMap k R S)
    (diagonalComplex k R)
  have h₂ := H.mapDerivedCategoryFactors.inv.naturality (diagonalComplexExtendIso k R S).hom
  have h₃ := diagonalSquareMap_comp_mapDerivedCategoryFactors k R S
  have h₄ := (DerivedCategory.Q.map_comp _ _).symm.trans
    (congrArg DerivedCategory.Q.map (unit_comp_diagonalComplexExtendIso k (R := R) S))
  have h₅ := diagonalExtendHom_eq_diagram H.mapDerivedCategory _ _ _ _ _ _ _
    (H.mapDerivedCategoryFactors.app (diagonalComplex k S)) _ h₁ h₂ h₄ h₃
  exact ((adj.homEquiv_counit _ _ _).symm.trans ((congrArg (adj.homEquiv _ _).symm
    (h₅.symm.trans (adj.homEquiv_unit _ _ _).symm)).trans (Equiv.symm_apply_apply _ _)))

variable [Module.Flat R S]

/-- For a flat epimorphism `R → S`, for example a localization, the extension of scalars of the
diagonal bimodule `R` is the diagonal bimodule `S`. -/
instance instIsIsoDiagonalExtendHom : IsIso (diagonalExtendHom k R S) := by
  have := (totalDerivedExtensionScalars.{u, u, u}
    (tensorSquareMap k R S)).isIso_comparison_app_of_flat (flat_tensorSquareMap k S)
      (diagonalComplex k R)
  rw [diagonalExtendHom_eq]
  exact (asIso ((totalDerivedExtensionScalars.{u, u, u} (tensorSquareMap k R S)).comparison.app
    (diagonalComplex k R)) ≪≫
    DerivedCategory.Q.mapIso (diagonalComplexExtendIso k R S)).isIso_hom

end Epi

end DCAG.CompleteIntersection
