/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.FlatPullback
public import Preliminaries.DerivedCategories.NilpotentOnCohomology
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Lift
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.Basic
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedCoherentEquivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Support
import Preliminaries.CohomologyOfSheaves.MoreMorphisms.PseudoCoherentThree.DerivedChowFourierMukai

/-!
# A power of a function annihilates a bounded coherent complex supported in its zero locus

Let `R` be the ring of global functions of an affine scheme, let `f : Y ⟶ Spec R` be a morphism from
a Noetherian algebraic space, and let `I ⊆ R` be an ideal.  If `C ∈ D^b_coh(Y)` is supported in the
preimage of `V(I)`, then for each `r ∈ I` multiplication by `r ^ n` on `C` is zero for all large
`n`.  For a coherent sheaf this is checked on an étale covering by an affine scheme.  A complex
with `m` cohomology sheaves is annihilated by the product of `m` elements that annihilate these
sheaves.

## Implementation notes

For one coherent sheaf the statement is [Stacks, Tag 07UK], which AxiomMath has for the
multiplication of a sheaf by an ideal.  Here `r` acts on `D(Y)` through the derived tensor product;
that this action on a sheaf is multiplication by the section `r` is itself checked on an étale
covering, so the annihilation is checked there directly.

## Main results

* `DCAG.AlgebraicSpace.eq_zero_of_pull_map_eq_zero_of_single`: a morphism between
  sheaves placed in one degree is zero if its pullback to an étale covering is zero.
* `DCAG.DirectImageLocalization.exists_forall_mulNatTrans_pow_app_eq_zero`: the annihilation
  of a bounded coherent complex by the powers of `r`.

## References

* [Lan26m] P. Lank, Lemma 2.16.
* [Stacks] The Stacks Project, Tag 07UK.

## Tags

algebraic space, coherent sheaf, support, annihilator
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory
open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.AlgebraicSpace

/-- An exact functor that detects zero objects is faithful on zero morphisms. -/
private theorem eq_zero_of_map_eq_zero {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Abelian 𝒞]
    [Abelian 𝒟] (F : 𝒞 ⥤ 𝒟) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ X, IsZero (F.obj X) → IsZero X) {X Y : 𝒞} (a : X ⟶ Y) (ha : F.map a = 0) : a = 0 := by
  have h : F.map (Abelian.factorThruImage a) ≫ F.map (Abelian.image.ι a) = 0 := by
    rw [← F.map_comp, Abelian.image.fac, ha]
  have h₁ : F.map (Abelian.image.ι a) = 0 := (cancel_epi _).1 (h.trans comp_zero.symm)
  have h₂ := hF _ (IsZero.of_mono_eq_zero _ h₁)
  rw [← Abelian.image.fac a, h₂.eq_of_src (Abelian.image.ι a) 0, comp_zero]

/-- Isomorphic functors send the same morphisms to zero. -/
private theorem map_eq_zero_of_natIso {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒟]
    {F G : 𝒞 ⥤ 𝒟} (e : F ≅ G) {X Y : 𝒞} (a : X ⟶ Y) (h : F.map a = 0) : G.map a = 0 := by
  rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, h, zero_comp, comp_zero]

variable {X V : AlgebraicSpaces B S hS} {φ : V ⟶ X}

/-- A morphism between modules placed in one degree is zero if its pullback along a surjective étale
morphism is zero. -/
theorem eq_zero_of_pull_map_eq_zero_of_single (hφ : IsEtale B S hS φ.hom)
    (hφ' : IsSurjective B S hS φ.hom) {F G : Space.Modules.{u, u} B S hS X.1 X.2} (n : ℤ)
    (a : (DerivedCategory.singleFunctor _ n).obj F ⟶ (DerivedCategory.singleFunctor _ n).obj G)
    (ha : (pull φ).map a = 0) : a = 0 := by
  have hflat : IsFlatHom φ := isFlat_of_isEtale B S hS hφ
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS φ hflat
  have := preservesFiniteColimits_modulePullback B S hS φ
  obtain ⟨e⟩ := nonempty_singleFunctor_comp_pull_iso hflat n
  obtain ⟨b, rfl⟩ := (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2)
    n).map_surjective a
  have h : (modulePullback B S hS φ).map b = 0 := by
    apply (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS V.1 V.2) n).map_injective
    rw [Functor.map_zero]
    exact map_eq_zero_of_natIso e b ha
  rw [eq_zero_of_map_eq_zero (modulePullback B S hS φ) (fun M hM ↦ ?_) b h, Functor.map_zero]
  have h₁ : IsZero ((pull φ).obj ((DerivedCategory.singleFunctor _ n).obj M)) :=
    ((DerivedCategory.singleFunctor _ n).map_isZero hM).of_iso (e.app M)
  have h₂ := isZero_of_forall_isZero_pull (φ := fun _ : Unit ↦ φ) (fun _ ↦ hφ)
    (fun x ↦ ⟨(), hφ' x⟩) _ fun _ ↦ h₁
  exact ((DerivedCategory.homologyFunctor _ n).map_isZero h₂).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app M).symm

end DCAG.AlgebraicSpace

namespace DCAG.DirectImageLocalization

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ Affine.space U)

/-- Multiplication by `r ^ n` vanishes on `C` for all large `n` if it does for one `n`. -/
theorem mulNatTrans_pow_app_eq_zero_of_le {r : Γ((toScheme B S hS).obj U, ⊤)} {C : D B S hS Y}
    {m n : ℕ} (hmn : m ≤ n) (h : (mulNatTrans f (r ^ m)).app C = 0) :
    (mulNatTrans f (r ^ n)).app C = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, mulNatTrans_mul, NatTrans.comp_app, h, zero_comp]

/-- An endomorphism of the identity functor vanishes on isomorphic objects at the same time. -/
private theorem app_eq_zero_of_iso {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (θ : 𝟭 𝒞 ⟶ 𝟭 𝒞)
    {X Y : 𝒞} (e : X ≅ Y) (h : θ.app Y = 0) : θ.app X = 0 :=
  (cancel_mono e.hom).1 ((θ.naturality e.hom).symm.trans
    ((congrArg (e.hom ≫ ·) h).trans (comp_zero.trans zero_comp.symm)))

/-- A coherent sheaf on `Spec A`, with `A` Noetherian, corresponds to a finite `A`-module. -/
private theorem exists_finite_iso_derivedAssociated [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)]
    {F : Space.Modules.{u, u} B S hS (Affine.space U).1 (Affine.space U).2}
    (hF : coh (Affine.space U) F) (i : ℤ) :
    ∃ N : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤),
      Module.Finite Γ((toScheme B S hS).obj U, ⊤) N ∧
      Nonempty ((singleAt (Affine.space U) i).obj F ≅
        (Affine.derivedAssociated U).obj ((DerivedCategory.singleFunctor _ i).obj N)) := by
  have hE : DerivedCategoryB.derivedCategoryBBounded (coh (Affine.space U))
      ((singleAt (Affine.space U) i).obj F) :=
    ⟨DerivedCategoryB.isBounded_singleFunctor_obj i F,
      DerivedCategoryB.derivedCategoryB_singleFunctor_obj _ (isWeakSerre_coh _) i hF⟩
  obtain ⟨hM, h⟩ := (Affine.isEquivalenceOn_boundedCoh_and_dminusCoh U).1
  obtain ⟨M, ⟨e⟩⟩ := h.essSurj.mem_essImage ⟨_, hE⟩
  refine ⟨(DerivedCategory.homologyFunctor _ i).obj M.obj, M.property.2 i, ⟨?_⟩⟩
  let e' := (DerivedCategory.homologyFunctor _ i).mapIso ((ObjectProperty.ι _).mapIso e) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ i).app F
  exact (singleAt (Affine.space U) i).mapIso (e'.symm ≪≫ Affine.homologyIso U M.obj i) ≪≫
    ((Affine.singleFunctorDerivedAssociatedIso U i).app _).symm

/-- Let `F` be a coherent sheaf on a Noetherian algebraic space `Y` over `Spec R`, placed in one
degree and supported in the preimage of `V(I)`.  Then a power of each `r ∈ I` annihilates `F`. -/
theorem exists_mulNatTrans_pow_app_single_eq_zero (hY : IsNoetherianSpace Y)
    (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) {r : Γ((toScheme B S hS).obj U, ⊤)} (hr : r ∈ I)
    {F : Space.Modules.{u, u} B S hS Y.1 Y.2} (hF : coh Y F) (i : ℤ)
    (hs : supp Y ((singleAt Y i).obj F) ⊆
      ptsMap f ⁻¹' Affine.zeroLocusPoints U I) :
    ∃ e : ℕ, (mulNatTrans f (r ^ e)).app ((singleAt Y i).obj F) = 0 := by
  obtain ⟨V, φ, hV, hφ, hφ'⟩ := exists_isAffine_isEtale_isSurjective hY.1
  have := isNoetherianRing_of_isEtale hY.2.2 φ hφ
  have hflat : IsFlatHom φ := isFlat_of_isEtale B S hS hφ
  have : IsLocallyNoetherian ((toScheme B S hS).obj V) :=
    isLocallyNoetherian_of_isOpenImmersion ((toScheme B S hS).obj V).isoSpec.hom
  have hloc := hasEtaleLocalProperty_yoneda_isLocallyNoetherian B S hS V
  obtain ⟨g, hg⟩ : ∃ g : V ⟶ U, φ ≫ f = schemeSpaceMap g :=
    ⟨yoneda.preimage (φ ≫ f).hom, ObjectProperty.hom_ext _ (yoneda.map_preimage _).symm⟩
  obtain ⟨c⟩ := nonempty_singleFunctor_comp_pull_iso hflat i
  obtain ⟨N, hN, ⟨d⟩⟩ := exists_finite_iso_derivedAssociated (U := V)
    (by rw [coh_eq_isCoherent] at hF ⊢
        exact isCoherent_modulePullback_of_isLocallyNoetherian φ hloc hF) i
  let k := c.app F ≪≫ d
  have hs' : supp _ ((Affine.derivedAssociated V).obj ((DerivedCategory.singleFunctor _ i).obj N)) ⊆
      Affine.zeroLocusPoints V (I.map (representedAffineCommRingCatHom B S hS g).hom) := by
    rw [← Affine.preimage_zeroLocusPoints, ← hg, ← supp_eq_of_iso k]
    refine (supp_pull_subset φ hs).trans fun p hp ↦ ?_
    exact (congrArg (· ∈ Affine.zeroLocusPoints U I) (ptsMap_comp_apply φ f p)).mpr hp
  obtain ⟨e, he⟩ := Affine.exists_pow_smul_id_eq_zero N i _ (Ideal.mem_map_of_mem _ hr) hs'
  refine ⟨e, eq_zero_of_pull_map_eq_zero_of_single hφ hφ' i _
    ((pull_map_mulNatTrans_app f φ _ _).trans ?_)⟩
  rw [hg]
  refine app_eq_zero_of_iso _ k ((mulNatTrans_app_derivedAssociated g _ _).1 ?_)
  rw [map_pow, ← CategoryTheory.Functor.map_id, ← Functor.map_smul, he, Functor.map_zero]

/-- Let `C ∈ D^b_coh(Y)` for a Noetherian algebraic space `Y` over `Spec R`, supported in the
preimage of `V(I)`.  For `r ∈ I`, multiplication by `r ^ n` on `C` is zero for all large `n`. -/
theorem exists_forall_mulNatTrans_pow_app_eq_zero (hY : IsNoetherianSpace Y)
    (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) {r : Γ((toScheme B S hS).obj U, ⊤)} (hr : r ∈ I)
    {C : D B S hS Y} (hC : DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U I) C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (mulNatTrans f (r ^ n)).app C = 0 := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hcoh⟩ := (dbCoh_iff_of_isNoetherian hY C).1 hC.1
  have h (i : ℤ) : ∃ e : ℕ, (mulNatTrans f (r ^ e)).app ((singleAt Y i).obj
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj C)) = 0 :=
    exists_mulNatTrans_pow_app_single_eq_zero f hY I hr (coh_eq_isCoherent Y ▸ hcoh i) i
      ((supp_singleAt_subset_iff i).2 ((Set.subset_iUnion _ i).trans hC.2))
  choose e he using h
  let m := (b + 1 - a).toNat
  let k := (Finset.Icc a b).sup e
  refine ⟨k * m, fun n hn ↦ mulNatTrans_pow_app_eq_zero_of_le f hn ?_⟩
  have hCa : C.IsGE a := by
    rw [DerivedCategory.isGE_iff]
    exact ha
  have hCb : C.IsLE (a + m - 1) := by
    rw [DerivedCategory.isLE_iff]
    exact fun i hi ↦ hb i (by lia)
  rw [pow_mul, mulNatTrans_pow]
  refine DerivedCategory.pow_app_eq_zero_of_app_homology_eq_zero
    (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _ a m C hCa hCb
    fun i ↦ ?_
  by_cases hi : i ∈ Finset.Icc a b
  · exact mulNatTrans_pow_app_eq_zero_of_le f (Finset.le_sup hi) (he i)
  · have hz : IsZero
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj C) := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      exact hi.elim (ha i) (hb i)
    exact ((DerivedCategory.singleFunctor (SheafOfModules.{u}
      (ringedToposStructureRingSheaf B S hS Y)) i).map_isZero hz).eq_of_src _ _

end DCAG.DirectImageLocalization
