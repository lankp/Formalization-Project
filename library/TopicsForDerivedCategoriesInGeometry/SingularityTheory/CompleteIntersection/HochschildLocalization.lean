/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalizationAway
public import Preliminaries.MoreOnAlgebra.Ext.HomFlatBaseChange
public import SchemeTheory.Schemes.OpenImmersionSpec
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HochschildSheafSections
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.OperatorLocalization

/-!
# Localization of the classes in $\operatorname{Ext}_{R \otimes_k R}(R, R)$

Let $R \to S$ be a flat epimorphism of $k$-algebras with $R \otimes_k R$ Noetherian, for example $S
= R_s$.  The isomorphism $R\operatorname{Hom}(M, N) \otimes^{\mathbf L} S^e \cong
R\operatorname{Hom}(M \otimes^{\mathbf L} S^e, N \otimes^{\mathbf L} S^e)$ over $R \otimes_k R$, for
$S^e = S \otimes_k S$ and $M = N = R$ ([Stacks, Tag 0A6A]), gives the localization map
$\operatorname{Ext}^n_{R \otimes_k R}(R, R) \to \operatorname{Ext}^n_{S \otimes_k S}(S, S)$.  For $S
= R_s$ it is the localization of the $R$-module at $s$, and it is the restriction from
$\operatorname{Spec}(R)$ to $D(s)$ of the isomorphism between the sections of the sheaf of
Hochschild classes over an affine open $\operatorname{Spec}(R)$ and $\operatorname{Ext}^n_{R
\otimes_k R}(R, R)$ ([Lan26l, Lemma 5.2]).

## Main definitions

* `DCAG.CompleteIntersection.localizedExt`: the localization of classes.

## Main results

* `DCAG.CompleteIntersection.localizedExt_hom`: its value on a class.
* `DCAG.CompleteIntersection.isLocalizedModule_localizedExt`: it is the localization at $s$.
* `DCAG.CompleteIntersection.sectionsHochschildSheafEquiv_restrict_eq_localizedExt`: the
  isomorphism of sections for $D(s)$ is the localization of the one for $\operatorname{Spec}(R)$.

## References

* [Lan26l], Lemma 5.2
* [Stacks, Tag 0A6A]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct
open CochainComplex.ExtendScalars CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)
open ModuleCat.Algebra DCAG.DerivedHom.BaseChangeIso

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

section Classes

variable (k : Type u) {R : Type u} (S : Type u) [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The action of $R$ on $\operatorname{Ext}^n_{S \otimes_k S}(S, S)$ is through $R \to S$. -/
theorem algebraMap_smul_ext_of_tower {n : ℕ} (r : R)
    (ξ : Abelian.Ext (diagonalModule k S) (diagonalModule k S) n) :
    algebraMap R S r • ξ = r • ξ := by
  ext
  rw [Abelian.Ext.smul_hom, Abelian.Ext.smul_hom, DerivedCategory.smul_eq_algebraMap_smul r,
    DerivedCategory.smul_eq_algebraMap_smul (algebraMap R S r),
    ← IsScalarTower.algebraMap_apply R S (S ⊗[k] S)]

variable [IsNoetherianRing (R ⊗[k] R)] [Module.Flat R S] [Epi (CommRingCat.ofHom (algebraMap R S))]

/-- For a flat epimorphism $R \to S$, the extension of scalars of the diagonal bimodule $R$ is the
diagonal bimodule $S$. -/
def diagonalExtendIso : (totalDerivedExtensionScalars.{u, u, u} (tensorSquareMap k R S)).functor.obj
    ((DerivedCategory.singleFunctor (ModuleCat.{u} (R ⊗[k] R)) 0).obj (diagonalModule k R)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (S ⊗[k] S)) 0).obj (diagonalModule k S) :=
  (asIso (diagonalExtendHom k R S) :
    (bimoduleExtend k R S).obj (diagonal k R) ≅ diagonal k S)

/-- The base change of classes $\operatorname{Ext}^n_{R \otimes_k R}(R, R) \to
\operatorname{Ext}^n_{S \otimes_k S}(S, S)$ of [Stacks, Tag 0A6A], for a flat epimorphism $R \to S$.
-/
def localizedExtAddHom (n : ℕ) : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n →+
    Abelian.Ext (diagonalModule k S) (diagonalModule k S) n :=
  extBaseChange (tensorSquareMap k R S) (flat_tensorSquareMap k S)
      (diagonalExtendIso k S) (diagonalExtendIso k S) n

/-- The map `localizedExtAddHom` is semilinear for $R \otimes_k R \to S \otimes_k S$. -/
theorem localizedExtAddHom_smul (n : ℕ) (a : R ⊗[k] R)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n) :
    localizedExtAddHom k S n (a • ξ) = tensorSquareMap k R S a • localizedExtAddHom k S n ξ := by
  rw [localizedExtAddHom, extBaseChange_smul]

/-- The map `localizedExtAddHom` is $R$-linear. -/
theorem localizedExtAddHom_smul_of_tower (n : ℕ) (r : R)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n) :
    localizedExtAddHom k S n (r • ξ) = r • localizedExtAddHom k S n ξ := by
  have h : tensorSquareMap k R S (algebraMap R (R ⊗[k] R) r) =
      algebraMap S (S ⊗[k] S) (algebraMap R S r) := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  refine (congrArg (localizedExtAddHom k S n) (algebraMap_smul_ext r ξ).symm).trans ?_
  rw [localizedExtAddHom_smul, h, algebraMap_smul_ext, algebraMap_smul_ext_of_tower]

/-- For a flat epimorphism $R \to S$ of $k$-algebras, for example $S = R_s$, with $R \otimes_k R$
Noetherian, the $R$-linear map $\operatorname{Ext}^n_{R \otimes_k R}(R, R) \to
\operatorname{Ext}^n_{S \otimes_k S}(S, S)$ which sends a class to its localization: $\xi \mapsto 1
\otimes \xi$ followed by the isomorphism of the extension of scalars of $R\operatorname{Hom}$ with
$R\operatorname{Hom}$ of the extensions of scalars ([Stacks, Tag 0A6A]). -/
def localizedExt (n : ℕ) : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n →ₗ[R]
    Abelian.Ext (diagonalModule k S) (diagonalModule k S) n :=
  { toFun := localizedExtAddHom k S n
    map_add' := map_add _
    map_smul' := fun r ξ ↦ localizedExtAddHom_smul_of_tower k S n r ξ }

omit [IsNoetherianRing (R ⊗[k] R)] in
/-- The extension of scalars of a morphism $R \to R[n]$ is `localizedMorphism`. -/
theorem baseChangeShiftedHom_diagonalExtendIso (n : ℕ)
    (x : diagonal k R ⟶ (diagonal k R)⟦(n : ℤ)⟧) :
    baseChangeShiftedHom (tensorSquareMap k R S) (diagonalExtendIso k S) (diagonalExtendIso k S) n x
      = localizedMorphism k S x := rfl

/-- The morphism $S \to S[n]$ of the class `localizedExtAddHom k S n ξ` is the extension of scalars
of the morphism of $\xi$. -/
theorem localizedExtAddHom_hom (n : ℕ)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n) :
    (localizedExtAddHom k S n ξ).hom =
      baseChangeShiftedHom (tensorSquareMap k R S) (diagonalExtendIso k S) (diagonalExtendIso k S) n
        ξ.hom := by
  rw [localizedExtAddHom, extBaseChange_hom]

/-- The morphism $S \to S[n]$ of the localization of a class is the localization of its morphism. -/
theorem localizedExt_hom (n : ℕ) (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n) :
    (localizedExt k S n ξ).hom = localizedMorphism k S ξ.hom :=
  (localizedExtAddHom_hom k S n ξ).trans (baseChangeShiftedHom_diagonalExtendIso k S n ξ.hom)

/-- **Lemma 5.2** (`lem:global_hoch`), the localization of the Ext module.  For $s \in R$, the map
$\operatorname{Ext}^n_{R \otimes_k R}(R, R) \to \operatorname{Ext}^n_{R_s \otimes_k R_s}(R_s, R_s)$
is the localization at $s$.  The ring $R_s \otimes_k R_s$ is the localization of $R \otimes_k R$ at
$s \otimes s$, [Stacks, Tag 0A6A] applies, and $s \otimes s$ acts as $s^2$.

Source statement: As $R\otimes_k R$ is Noetherian and $R$ is a finite module over it, Tag 0A6A shows
that localization at $s\otimes s$ yields $\operatorname{Ext}_{R\otimes_k
R}^2(R,R)\otimes_{R\otimes_k R}(R_s\otimes_k R_s)\cong\operatorname{Ext}_{R_s\otimes_k
R_s}^2(R_s,R_s)$. This isomorphism is the canonical one; that is, it sends the class of a morphism
to the class of its localization. Since the kernel of $R\otimes_k R\to R$ annihilates the Ext module
on the left, $s\otimes s$ acts on it as $s^2$. Thus, the left-hand side is
$\operatorname{Ext}_{R\otimes_k R}^2(R,R)\otimes_R R_s$. -/
@[paper Lan26l "lem:global_hoch" "(localization of Ext)"]
theorem isLocalizedModule_localizedExt (s : R) [IsLocalization.Away s S] (n : ℕ) :
    IsLocalizedModule (Submonoid.powers s) (localizedExt k (R := R) S n) := by
  refine isLocalizedModule_extBaseChange (tensorSquareMap k R S) (flat_tensorSquareMap k S)
      (diagonalExtendIso k S) (diagonalExtendIso k S) n (s ⊗ₜ[k] s)
      (IsLocalization.Away.tensorProduct_map s s) s 2 (tmul_self_smul_ext k s) (fun ξ ↦ ?_) ?_ _
        fun _ ↦ rfl
  · have h : tensorSquareMap k R S (s ⊗ₜ[k] s) = algebraMap R S s ⊗ₜ[k] algebraMap R S s := by simp
    rw [h, tmul_self_smul_ext, ← map_pow, algebraMap_smul_ext_of_tower]
  · refine (Module.End.isUnit_iff _).2 ?_
    obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := S) s
    have h (y : Abelian.Ext (diagonalModule k S) (diagonalModule k S) n) :
        algebraMap R (Module.End R _) s y = (v : S) • y := by
      rw [Module.algebraMap_end_apply, hv, algebraMap_smul_ext_of_tower]
    refine Function.bijective_iff_has_inverse.2
      ⟨fun y ↦ ((v⁻¹ : Sˣ) : S) • y, fun y ↦ ?_, fun y ↦ ?_⟩
    · simp only [h, smul_smul, Units.inv_mul, one_smul]
    · simp only [h, smul_smul, Units.mul_inv, one_smul]

omit [IsNoetherianRing (R ⊗[k] R)] in
/-- A morphism $S \to S[n]$ which commutes with $x \colon R \to R[n]$ and the map $R \to S$ is the
localization of $x$. -/
theorem eq_localizedMorphism {n : ℤ} (x : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (y : diagonal k S ⟶ (diagonal k S)⟦n⟧)
    (h : x ≫ (diagonalSquareMap k R S)⟦n⟧' = diagonalSquareMap k R S ≫
      (tensorRestrict k R S).mapDerivedCategory.map y ≫
        ((tensorRestrict k R S).mapDerivedCategory.commShiftIso n).hom.app _) :
    y = localizedMorphism k S x := by
  have h' := h.symm.trans (comp_diagonalSquareMap_shift k S x)
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at h'
  have key (z : diagonal k S ⟶ (diagonal k S)⟦n⟧) :
      (totalDerivedExtensionScalarsAdjunction (tensorSquareMap k R S)).homEquiv _ _
        (diagonalExtendHom k R S ≫ z) =
        diagonalSquareMap k R S ≫ (tensorRestrict k R S).mapDerivedCategory.map z := by
    rw [Adjunction.homEquiv_naturality_right, homEquiv_diagonalExtendHom]
  rw [← cancel_epi (diagonalExtendHom k R S)]
  exact ((totalDerivedExtensionScalarsAdjunction (tensorSquareMap k R S)).homEquiv _ _).injective
    ((key y).trans (h'.trans (key _).symm))

end Classes

section Restrict

variable {k R R' : Type u} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [Algebra R R'] [IsScalarTower k R R'] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) (j' : Spec (.of R') ⟶ X)
  [IsOpenImmersion j'] (hj' : j' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R')))
  (ha : Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ j = j')
  [IsNoetherianRing k] [LocallyOfFiniteType f] [IsSeparated f]

omit [IsSeparated f] in
include hj in
/-- For $X$ locally of finite type over a Noetherian ring $k$ and $\operatorname{Spec}(R)$ open in
$X$, the ring $R \otimes_k R$ is Noetherian. -/
theorem isNoetherianRing_tensorProduct_of_isOpenImmersion : IsNoetherianRing (R ⊗[k] R) := by
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    hj ▸ inferInstance
  have : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h)
  have : Algebra.FiniteType k (R ⊗[k] R) := .trans (S := R) inferInstance inferInstance
  exact Algebra.FiniteType.isNoetherianRing k (R ⊗[k] R)

include ha in
/-- For $\operatorname{Spec}(R') \subseteq \operatorname{Spec}(R)$ open in $X$, the map
$R \to R'$ is flat. -/
theorem flat_of_specMap_comp_eq : Module.Flat R R' :=
  have := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' _ ha
  RingHom.flat_algebraMap_iff.1
    (CommRingCat.flat_of_isOpenImmersion_specMap (CommRingCat.ofHom (algebraMap R R')))

include ha in
/-- For $\operatorname{Spec}(R') \subseteq \operatorname{Spec}(R)$ open in $X$, the map
$R \to R'$ is an epimorphism of rings. -/
theorem epi_of_specMap_comp_eq : Epi (CommRingCat.ofHom (algebraMap R R')) :=
  have := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' _ ha
  CommRingCat.epi_of_isOpenImmersion_specMap (CommRingCat.ofHom (algebraMap R R'))

/-- **Lemma 5.2** (`lem:global_hoch`), the isomorphism (5.1) (`eq:local_hoch`) for a smaller affine
open subset.  Let $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$, for example
$U' = D(s)$ and $R' = R_s$.  If (5.1) for $U$ sends $v \in \Gamma(U, \mathcal{V})$ to $\xi$, then
(5.1) for $U'$ sends $v|_{U'}$ to the localization of $\xi$.

Source statement: Consequently, the isomorphism (5.1) for $D(s)$ agrees with the restriction of the
one for $U$. -/
@[paper Lan26l "lem:global_hoch" "(second claim, localization)"]
theorem sectionsHochschildSheafEquiv_restrict_eq_localizedExt
    (v : (sectionsChart j).obj (hochschildSheaf f)) :
    haveI := isNoetherianRing_tensorProduct_of_isOpenImmersion f j hj
    haveI := flat_of_specMap_comp_eq j j' ha
    haveI := epi_of_specMap_comp_eq j j' ha
    sectionsHochschildSheafEquiv f j' hj'
        (sectionsChartRestrict j j' (CommRingCat.ofHom (algebraMap R R')) ha _ v) =
      localizedExt k R' 2 (sectionsHochschildSheafEquiv f j hj v) := by
  have := isNoetherianRing_tensorProduct_of_isOpenImmersion f j hj
  have := flat_of_specMap_comp_eq j j' ha
  have := epi_of_specMap_comp_eq j j' ha
  apply Abelian.Ext.homLinearEquiv (R := R' ⊗[k] R').injective
  exact (eq_localizedMorphism k R' _ _
    (sectionsHochschildSheafEquiv_restrict f j hj j' hj' ha v)).trans
    (localizedExt_hom k R' 2 _).symm

end Restrict

end DCAG.CompleteIntersection
