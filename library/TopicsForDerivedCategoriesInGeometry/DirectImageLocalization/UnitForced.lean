/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.ZeroLocus
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedEquivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.PowerTorsion
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.SupportedComparison
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardShift
import Preliminaries.DerivedCategories.Modules.ResidueFieldDetection
import Preliminaries.MoreOnAlgebra.Koszul.Tensor.Homology
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Ascent
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ClosedFibrePoint
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Fraction
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Splitting
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.UnitTensor
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence
import TriangulatedCategories.UnitCone

/-!
# Full direct images over a local ring

Let `(A, 𝔞, κ)` be a Noetherian local ring and `q : W ⟶ Spec A` a proper morphism of algebraic
spaces with `W` nonempty.  If one of the functors `Φ_q` and `Φ_q^{𝔞}` on the Verdier quotients of
`D^b_coh(W)` and `D^b_{coh,|q|⁻¹(𝔞)}(W)` is full, then `𝒪 ⟶ Rq_*𝒪_W` is an isomorphism.

## Main results

* `DCAG.DirectImageLocalization.isStructureUnitIso_of_full`: if the functor of `q` on the quotients
  is full, then `𝒪 ⟶ Rq_*𝒪_W` is an isomorphism (Lemma 6.8).

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 6.8.
* [Stacks] The Stacks Project, Tags 0621, 0663 and 06XS.

## Tags

derived direct image, Verdier quotient, Koszul complex, fully faithful functor
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated IsLocalRing
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open MonoidalCategory DerivedCategory.DerivedTensor

universe u
namespace DCAG.DirectImageLocalization
open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic
open DCAG.Examples.Elliptic (dbCoh_structureObj)
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W X : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

/-- Let `C` be a cone of the unit `K ⟶ Rq_*Lq^*K`, where `Lq^*K` lies in
`𝒞 = D^b_{coh,|q|⁻¹(T)}(W)`. If `Φ_q^T` is full, then `Hom(C, Rq_*B) = 0` for every `B` in `𝒞`: a
morphism `φ` on `Rq_*Lq^*K` is the image of a fraction with denominator `s : E ⟶ Lq^*K`, and `s`
has a section. -/
private theorem eq_zero_of_full {q : W ⟶ X} (hX : IsNoetherianSpace X) (hq : IsProperHom q)
    {T : Set (Pts X)} (hT : IsClosed T) [(quotientPush q hX hq hT).Full] {E Q : D B S hS X}
    (hE : DbCohSupported W (ptsMap q ⁻¹' T) ((pull q).obj E))
    {b : (push q).obj ((pull q).obj E) ⟶ Q} {c : Q ⟶ E⟦(1 : ℤ)⟧}
    (hQ : Triangle.mk ((pullPushAdj q).unit.app E) b c ∈ distTriang _) {F : D B S hS W}
    (hF : DbCohSupported W (ptsMap q ⁻¹' T) F) (u : Q ⟶ (push q).obj F) : u = 0 := by
  refine (pullPushAdj q).eq_zero_of_distinguished_unit hQ (fun v ↦ ?_) u
  obtain ⟨G, s, γ, hs, h⟩ := exists_isIso_map_and_map_comp_eq q hX hq hT
    (A₀ := ⟨_, hE⟩) (A := ⟨F, hF⟩) (ObjectProperty.homMk v)
  exact (pullPushAdj q).exists_map_eq_of_isIso_map s.hom γ.hom
    (inferInstanceAs (IsIso ((DbCohSupported X T).ι.map ((supportedPush q hX hq hT).map s))))
    (congrArg (·.hom) h)

/-- An object of `D^b_coh(Spec A)` corresponds to an object of `D⁻(A)` with finitely generated
cohomology, under the equivalence `D(A) ≌ D_qc(Spec A)` ([Lan26m, Lemma 2.6 (1)]). -/
private theorem exists_derivedAssociated_iso (hU : IsNoetherianSpace (Affine.space U))
    {C : D B S hS (Affine.space U)} (hC : DbCoh (Affine.space U) C) :
    ∃ M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)),
      DerivedCategory.TStructure.t.minus M ∧
      (∀ n, Module.Finite Γ((toScheme B S hS).obj U, ⊤)
        ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) n).obj M)) ∧
      Nonempty ((Affine.derivedAssociated U).obj M ≅ C) := by
  have := isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
  obtain ⟨h, hE⟩ := (Affine.isEquivalenceOn_boundedCoh_and_dminusCoh (U := U)).1
  have hC' := (BaseChange.dbCoh_iff_of_isNoetherian hU _).1 hC
  let C' : (DerivedCategoryB.derivedCategoryBBounded (coh (Affine.space U))).FullSubcategory :=
    ⟨C, hC'.1, fun n ↦ (Duality.coh_iff_isCoherent _ _).2 (hC'.2 n)⟩
  obtain ⟨M, ⟨e⟩⟩ := hE.essSurj.mem_essImage C'
  obtain ⟨n, hn⟩ := M.property.1.2
  exact ⟨M.obj, ⟨n, (DerivedCategory.isLE_iff _ n).2 hn⟩, M.property.2,
    ⟨(DerivedCategoryB.derivedCategoryBBounded (coh (Affine.space U))).ι.mapIso e⟩⟩

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- A triangulated functor `Φ : D(A) ⥤ D(X)` with `Φ(A) ≅ 𝒪_X` takes the Koszul object of a finite
sequence into `D^b_coh(X)`. -/
private theorem dbCoh_obj_koszul {X : AlgebraicSpaces B S hS}
    (Φ : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ⥤ D B S hS X)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (i : Φ.obj (𝟙_ _) ≅ structureObj X)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) : DbCoh X (Φ.obj (DerivedCategory.Koszul.obj x)) :=
  have := isTriangulated_dbCoh X
  (DerivedCategory.Koszul.prop_map_obj_and_prop_map_dualObj (F := Φ) (DbCoh X)
    ((DbCoh X).prop_of_iso i.symm (dbCoh_structureObj X)) x).1

/-- For the Koszul object `K` of elements `x` of `A`, the object `Lq^*K` is bounded and coherent,
and is supported in `|q|⁻¹(V(x))`, as `x` annihilates the cohomology of `K` ([Stacks, Tag 0663]).
-/
private theorem dbCohSupported_pull_koszul (q : W ⟶ Affine.space U)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) :
    DbCohSupported W (ptsMap q ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x}))
      ((pullAffine q).obj (DerivedCategory.Koszul.obj x)) := by
  obtain ⟨_, _⟩ := exists_commShift_isTriangulated_pullAffine q
  refine ⟨dbCoh_obj_koszul (pullAffine q) (pullAffineUnitIso q) x, supp_pull_subset q ?_⟩
  have hx : (Ideal.span {y | y ∈ x}).FG := Submodule.fg_span x.finite_toSet
  refine (Affine.supp_subset_zeroLocusPoints_iff _ _ hx (Iso.refl _)).2 fun i z ↦
    ⟨1, fun a ha ↦ ?_⟩
  rw [pow_one] at ha
  exact Module.mem_annihilator.1
    (DerivedCategory.Koszul.span_le_annihilator_homology_obj x i ha) z

/-- Let `C` be in `D^b_coh(Spec A)` with `Hom(C, Rq_*B) = 0` for every bounded coherent `B`
supported in the closed fibre.  Then `C = 0`: the shifts of the residue field of a closed point of
the closed fibre give `Hom(C, L[i]) = 0` for all `i`, with a nonzero module `L` over `κ`. -/
private theorem isZero_of_forall_eq_zero [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) {q : W ⟶ Affine.space U} (hq : IsProperHom q)
    [Nonempty (Pts W)] {C : D B S hS (Affine.space U)} (hC : DbCoh (Affine.space U) C)
    (h : ∀ F, DbCohSupported W (ptsMap q ⁻¹'
      Affine.zeroLocusPoints U (maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) F →
        ∀ u : C ⟶ (push q).obj F, u = 0) : IsZero C := by
  obtain ⟨F, L, hF, hL, hL', ⟨e⟩⟩ := exists_dbCohSupported_push_iso_single hU q hq
  obtain ⟨M, hM, hM', ⟨i⟩⟩ := exists_derivedAssociated_iso hU hC
  refine ((Affine.derivedAssociated U).map_isZero
    (DerivedCategory.isZero_of_forall_hom_singleFunctor_eq_zero hM hM' hL' fun n f ↦ ?_)).of_iso
      i.symm
  let σ : (Affine.derivedAssociated U).obj ((DerivedCategory.singleFunctor _ n).obj L) ≅
      (push q).obj (F⟦-n⟧) :=
    (Affine.derivedAssociated U).mapIso
      (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by simp)).symm.app L) ≪≫
      ((Affine.derivedAssociated U).commShiftIso (-n)).app _ ≪≫
      (shiftFunctor _ (-n)).mapIso e.symm ≪≫ (((push q).commShiftIso (-n)).app F).symm
  have h₁ := h _ (ObjectProperty.le_shift _ (-n) _ hF)
    (i.inv ≫ (Affine.derivedAssociated U).map f ≫ σ.hom)
  have h₂ : (Affine.derivedAssociated U).map f = 0 := by
    rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h₁
  have := Affine.faithful_derivedAssociated U
  exact (Affine.derivedAssociated U).map_eq_zero_iff.1 h₂

/-- Let `K` be the Koszul object of elements of `𝔞`, and let `C₀` be in `D^b_coh(Spec A)`.  If
`C₀ ⊗^L K = 0`, then `C₀ = 0`. -/
private theorem isZero_of_isZero_tensorObj_koszul [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) {x : List Γ((toScheme B S hS).obj U, ⊤)}
    (hx : ∀ y ∈ x, y ∈ maximalIdeal Γ((toScheme B S hS).obj U, ⊤))
    {C : D B S hS (Affine.space U)} (hC : DbCoh (Affine.space U) C)
    (h : IsZero (tensorObj C ((Affine.derivedAssociated U).obj (DerivedCategory.Koszul.obj x)))) :
    IsZero C := by
  obtain ⟨M, hM, hM', ⟨i⟩⟩ := exists_derivedAssociated_iso hU hC
  obtain ⟨θ⟩ := Affine.nonempty_tensor_comp_derivedAssociated_iso U
  refine ((Affine.derivedAssociated U).map_isZero
    (DerivedCategory.Koszul.isZero_of_isZero_tensorObj x hx hM hM' ?_)).of_iso i.symm
  have h₁ : IsZero ((Affine.derivedAssociated U).obj
      (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
        Γ((toScheme B S hS).obj U, ⊤)).tensor.obj M).obj (DerivedCategory.Koszul.obj x))) :=
    h.of_iso ((θ.app M).app _ ≪≫ ((tensor (Affine.space U)).mapIso i).app _)
  have := Affine.full_derivedAssociated U
  have := Affine.faithful_derivedAssociated U
  exact IsZero.of_full_of_faithful_of_isZero (Affine.derivedAssociated U) _ h₁

/-- The cone of a morphism of `D^b_coh(X)` lies in `D^b_coh(X)`. -/
private theorem dbCoh_of_distinguished {X : AlgebraicSpaces B S hS} {K L M : D B S hS X} {f : K ⟶ L}
    {g : L ⟶ M} {δ : M ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang (D B S hS X))
    (hK : DbCoh X K) (hL : DbCoh X L) : DbCoh X M :=
  have := isTriangulated_dbCoh X
  (DbCoh X).ext_of_isTriangulatedClosed₃ _ hT hK hL

/-- Lemma 6.8 for `Φ_q^T`, where `T = V(x)` for a finite sequence `x` in `𝔞`.  The empty sequence is
the case of `Φ_q`, with `K = A`; a system of generators of `𝔞` is the case of `Φ_q^{𝔞}`. -/
private theorem isStructureUnitIso_of_full_quotientPush
    [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (q : W ⟶ Affine.space U) (hq : IsProperHom q)
    [Nonempty (Pts W)] {x : List Γ((toScheme B S hS).obj U, ⊤)}
    (hx : ∀ y ∈ x, y ∈ maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) {T : Set (Pts (Affine.space U))}
    (hT : IsClosed T) (hxT : Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x}) = T)
    (h : (quotientPush q hU hq hT).Full) : IsStructureUnitIso q := by
  let E := (Affine.derivedAssociated U).obj (DerivedCategory.Koszul.obj x)
  have hE : DbCohSupported W (ptsMap q ⁻¹' T) ((pull q).obj E) :=
    hxT ▸ dbCohSupported_pull_koszul q x
  obtain ⟨C₀, k, d, hC₀⟩ := distinguished_cocone_triangle (structureUnit q)
  obtain ⟨b, c, hQ⟩ := exists_distinguished_unit_app_tensorObj q (isQuasiCompact_of_isProper hq)
    (isQuasiSeparated_of_isProper hq) hC₀ (Affine.dqc_derivedAssociated U _)
  have hE' : DbCoh (Affine.space U) E := dbCoh_obj_koszul (Affine.derivedAssociated U)
    ((Affine.derivedAssociated U).mapIso (DerivedCategory.DerivedTensor.unitIso _) ≪≫
      representedAffineDerivedAssociatedSingleUnitIso B S hS U 0) x
  have hC := dbCoh_of_distinguished hQ hE' (dbCoh_push q hU hq _ hE.1)
  have hC₀' := dbCoh_of_distinguished hC₀
    (dbCoh_structureObj _) (dbCoh_push q hU hq _ (dbCoh_structureObj _))
  have hle : Affine.zeroLocusPoints U (maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) ⊆ T :=
    hxT ▸ fun p hp ↦ PrimeSpectrum.zeroLocus_anti_mono_ideal (Ideal.span_le.2 hx) hp
  have hz := isZero_of_forall_eq_zero hU hq hC fun F hF u ↦
    eq_zero_of_full hU hq hT hE hQ ⟨hF.1, hF.2.trans (Set.preimage_mono hle)⟩ u
  exact (Triangle.isZero₃_iff_isIso₁ _ hC₀).1 (isZero_of_isZero_tensorObj_koszul hU hx hC₀' hz)

/-- **Lemma 6.8** (`lem:unit-forced`): let `(A, 𝔞, κ)` be a Noetherian local ring and
`q : W ⟶ Spec A` a proper morphism of algebraic spaces with `W` nonempty.  If `Φ_q` or `Φ_q^{𝔞}` is
full, then `𝒪_{Spec A} ⟶ Rq_*𝒪_W` is an isomorphism.

Source statement: "Let $(A,\mathfrak{a},\kappa)$ be a Noetherian local ring and
$q\colon W \to \operatorname{Spec}(A)$ be a proper morphism of algebraic spaces with $W$ nonempty.
Denote also by $\mathfrak{a}$ the closed point of $\operatorname{Spec}(A)$. If $\Phi_q$ or
$\Phi^{\{\mathfrak{a}\}}_q$ is fully faithful, then $q$ satisfies
$\mathcal{O}_{\operatorname{Spec}(A)} \cong \mathbf{R}q_\ast\mathcal{O}_W$."

The ring `A` is the ring of functions of an affine scheme `U` with `Spec A` Noetherian, and the
closed point is `V(𝔞)`.  Only fullness is assumed, which a fully faithful functor has; so this
implies the printed statement.  **Remark 11.15** (`rem:spaces-unit`) is the same statement. -/
@[paper Lan26m "lem:unit-forced", paper Lan26m "rem:spaces-unit"]
theorem isStructureUnitIso_of_full [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (q : W ⟶ Affine.space U) (hq : IsProperHom q)
    [Nonempty (Pts W)]
    (h : (quotientPushTop q hU hq).Full ∨ (quotientPush q hU hq (Affine.isClosed_zeroLocusPoints
        (maximalIdeal Γ((toScheme B S hS).obj U, ⊤)))).Full) :
    IsStructureUnitIso q := by
  obtain h | h := h
  · refine isStructureUnitIso_of_full_quotientPush hU q hq (x := []) (by simp) isClosed_univ
      (Set.eq_univ_of_forall fun p ↦ ?_) h
    exact (Affine.mem_zeroLocusPoints_span_iff _ p).2 (by simp)
  · have := isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
    obtain ⟨s, hs⟩ := (maximalIdeal Γ((toScheme B S hS).obj U, ⊤)).fg_of_isNoetherianRing
    have hs' : Ideal.span {y | y ∈ s.toList} = maximalIdeal Γ((toScheme B S hS).obj U, ⊤) := by
      simpa using hs
    exact isStructureUnitIso_of_full_quotientPush hU q hq
      (fun y hy ↦ hs' ▸ Ideal.subset_span hy) _ (congrArg _ hs') h

end DCAG.DirectImageLocalization
