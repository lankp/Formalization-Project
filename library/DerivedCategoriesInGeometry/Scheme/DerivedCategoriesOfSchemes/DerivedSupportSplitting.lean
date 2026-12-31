/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedMayerVietorisTriangle
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper

/-!
# Splitting an object by a decomposition of its support

Let $X$ be a scheme and $E$ an object of $D^b_{\mathrm{coh}}(X)$. If the support of $E$ is the
disjoint union of two nonempty closed subsets, then $E$ is the direct sum of two nonzero objects.
Hence the support of a nonzero object whose endomorphism ring has no idempotents besides $0$ and
$1$ is connected.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_iso_biprod_of_derivedSupp_eq_union`: the splitting.
* `AlgebraicGeometry.Scheme.Modules.isConnected_derivedSupp`: the support is connected.

## References

* [Stacks Project, Tag 08BV](https://stacks.math.columbia.edu/tag/08BV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Duality DCAG.Duality.Coherator

universe w u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The restriction of an object $E$ of $D(X)$ to an open subset $U$ is zero if and only if the
supports of the cohomology sheaves of $E$ do not meet $U$. -/
theorem isZero_derivedRestrict_obj_iff [HasDerivedCategory.{w} X.Modules] (U : X.Opens)
    [HasDerivedCategory.{w} U.toScheme.Modules] (E : DerivedCategory X.Modules)
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsFiniteType) :
    IsZero ((OpenImmersion.derivedRestrict U.ι).obj E) ↔ ∀ j : ℤ,
      Disjoint (U : Set X)
        (SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E)) := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  refine forall_congr' fun j ↦ ?_
  have := hE j
  let e := ((restrictFunctor U.ι).mapDerivedCategoryHomologyIso j).app E ≪≫
    (restrictFunctorIsoPullback U.ι).app _
  refine e.isZero_iff.trans ((⟨SheafOfModules.supp_eq_empty_of_isZero,
    SheafOfModules.isZero_of_supp_eq_empty _⟩ : _ ↔ _).trans ?_)
  rw [DCAG.Modules.supp_pullback, Set.preimage_eq_empty_iff, Scheme.Opens.range_ι,
    disjoint_comm]

/-- If the image of an object $E$ under an equivalence of additive categories is the direct sum of
two nonzero objects, then so is $E$. -/
private theorem exists_iso_biprod_of_equivalence {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] (c : C ≌ D)
    {E : C} (h : ∃ K₁ K₂ : D, ¬ IsZero K₁ ∧ ¬ IsZero K₂ ∧
      Nonempty (c.functor.obj E ≅ K₁ ⊞ K₂)) :
    ∃ E₁ E₂ : C, ¬ IsZero E₁ ∧ ¬ IsZero E₂ ∧ Nonempty (E ≅ E₁ ⊞ E₂) := by
  obtain ⟨K₁, K₂, h₁, h₂, ⟨e⟩⟩ := h
  have := preservesBinaryBiproducts_of_preservesBinaryProducts c.inverse
  have hne (K : D) (hK : ¬ IsZero K) : ¬ IsZero (c.inverse.obj K) := fun h0 ↦
    hK ((c.functor.map_isZero h0).of_iso (c.counitIso.app K).symm)
  exact ⟨_, _, hne _ h₁, hne _ h₂,
    ⟨c.unitIso.app E ≪≫ c.inverse.mapIso e ≪≫ c.inverse.mapBiprod _ _⟩⟩

section Split

attribute [local instance] Scheme.Modules.hasDerivedCategory

/-- At the locally small model of $D(X)$: if two open subsets $U$ and $V$ cover $X$, the restriction
of $K$ to $U \cap V$ is zero and those to $U$ and $V$ are not, then $K$ is the direct sum of two
nonzero objects. -/
private theorem exists_iso_biprod_of_isZero_derivedRestrict (K : DerivedCategory X.Modules)
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (h : IsZero ((OpenImmersion.derivedRestrict (U ⊓ V).ι).obj K))
    (hU : ¬ IsZero ((OpenImmersion.derivedRestrict U.ι).obj K))
    (hV : ¬ IsZero ((OpenImmersion.derivedRestrict V.ι).obj K)) :
    ∃ K₁ K₂ : DerivedCategory X.Modules, ¬ IsZero K₁ ∧ ¬ IsZero K₂ ∧ Nonempty (K ≅ K₁ ⊞ K₂) := by
  have hne (W : X.Opens) (hW : ¬ IsZero ((OpenImmersion.derivedRestrict W.ι).obj K)) :
      ¬ IsZero ((restrictPushforwardFunctor W).obj K) := fun h0 ↦
    hW (((OpenImmersion.derivedRestrict W.ι).map_isZero h0).of_iso
      (asIso ((OpenImmersion.derivedRestrictPushforwardAdjunction W.ι).counit.app _)).symm)
  obtain ⟨a, b, c, hT⟩ := exists_distTriang_self U V hUV K
  have : IsIso a := (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((derivedPushforward _).map_isZero h)
  exact ⟨_, _, hne U hU, hne V hV, ⟨asIso a⟩⟩

end Split

attribute [local instance] HasDerivedCategory.standard

/-- The cohomology sheaves of an object of $D(X)$ at the standard model and at the locally small
model are isomorphic. -/
theorem nonempty_homology_schemeModulesComparison_iso (E : DerivedCategory X.Modules) (j : ℤ) :
    Nonempty ((@DerivedCategory.homologyFunctor X.Modules _ _ (hasDerivedCategory X) j).obj
        ((DCAG.DerivedModel.schemeModulesComparison X).functor.obj E) ≅
      (DerivedCategory.homologyFunctor X.Modules j).obj E) := by
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let H' := @DerivedCategory.homologyFunctor X.Modules _ _ (hasDerivedCategory X) j
  let Q' := @DerivedCategory.Q X.Modules _ _ (hasDerivedCategory X)
  let c : (DCAG.DerivedModel.schemeModulesComparison X).functor.obj
      (DerivedCategory.Q.obj K) ≅ Q'.obj K :=
    (eqToIso (DCAG.Injectives.grothendieckModelEquiv_comp_Q X.Modules)).app K
  exact ⟨H'.mapIso ((DCAG.DerivedModel.schemeModulesComparison X).functor.mapIso e.symm ≪≫
      c) ≪≫
    (@DerivedCategory.homologyFunctorFactors X.Modules _ _ (hasDerivedCategory X) j).app K ≪≫
    ((DerivedCategory.homologyFunctorFactors X.Modules j).app K).symm ≪≫
    (DerivedCategory.homologyFunctor X.Modules j).mapIso e⟩

/-- **Lemma 2.2 (2)** (`lem:supports`).

Source statement: "If $\operatorname{Supp}(A)$ is the disjoint union of two nonempty closed
subsets, then $A$ is the direct sum of two nonzero objects."

Let $E$ be an object of $D^b_{\mathrm{coh}}(X)$ whose support is the disjoint union of two
nonempty closed subsets. Then $E$ is the direct sum of two nonzero objects of $D(X)$. -/
@[paper Lan26n "lem:supports" "(2)"]
theorem exists_iso_biprod_of_derivedSupp_eq_union {E : DerivedCategory X.Modules}
    (hE : boundedCoherentDerived X E) {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (hS0 : S.Nonempty) (hT0 : T.Nonempty) (hST : Disjoint S T) (h : derivedSupp E = S ∪ T) :
    ∃ E₁ E₂ : DerivedCategory X.Modules, ¬ IsZero E₁ ∧ ¬ IsZero E₂ ∧ Nonempty (E ≅ E₁ ⊞ E₂) := by
  let c := DCAG.DerivedModel.schemeModulesComparison X
  let U : X.Opens := ⟨Tᶜ, hT.isOpen_compl⟩
  let V : X.Opens := ⟨Sᶜ, hS.isOpen_compl⟩
  have key (W : X.Opens) : IsZero ((@OpenImmersion.derivedRestrict _ _ W.ι _
      (hasDerivedCategory _) (hasDerivedCategory _)).obj (c.functor.obj E)) ↔
      Disjoint (W : Set X) (S ∪ T) := by
    rw [@isZero_derivedRestrict_obj_iff _ (hasDerivedCategory _) _ (hasDerivedCategory _),
      ← h, derivedSupp_eq_iUnion, Set.disjoint_iUnion_right]
    · refine forall_congr' fun j ↦ ?_
      rw [SheafOfModules.supp_eq_of_iso (nonempty_homology_schemeModulesComparison_iso E j).some]
    · intro j
      have := (hE.2 j).isFiniteType
      exact DCAG.SheafOfModules.isFiniteType_of_iso
        (nonempty_homology_schemeModulesComparison_iso E j).some.symm
  have : HasBinaryBiproducts (@DerivedCategory X.Modules _ _ (hasDerivedCategory X)) := by
    let := hasDerivedCategory X
    infer_instance
  refine exists_iso_biprod_of_equivalence c
    (exists_iso_biprod_of_isZero_derivedRestrict (c.functor.obj E) U V ?_ ?_ ?_ ?_)
  · ext x
    simpa [U, V, ← not_and_or] using fun hx hx' ↦ Set.disjoint_left.1 hST hx' hx
  · rw [key]
    exact Set.disjoint_left.2 fun x hx ↦ by simpa [U, V, and_comm] using hx
  · rw [key, Set.not_disjoint_iff]
    obtain ⟨x, hx⟩ := hS0
    exact ⟨x, Set.disjoint_left.1 hST hx, .inl hx⟩
  · rw [key, Set.not_disjoint_iff]
    obtain ⟨x, hx⟩ := hT0
    exact ⟨x, Set.disjoint_right.1 hST hx, .inr hx⟩

/-- **Lemma 2.2 (3)** (`lem:supports`).

Source statement: "If $A$ is not zero and its endomorphism ring has no idempotents besides $0$ and
$1$, then $\operatorname{Supp}(A)$ is connected."

Let $E$ be a nonzero object of $D^b_{\mathrm{coh}}(X)$ whose endomorphism ring has no
idempotents besides $0$ and $1$. Then $\operatorname{Supp}(E)$ is connected. -/
@[paper Lan26n "lem:supports" "(3)"]
theorem isConnected_derivedSupp {E : DerivedCategory X.Modules}
    (hE : boundedCoherentDerived X E) (hE0 : ¬ IsZero E)
    (hid : ∀ p : End E, IsIdempotentElem p → p = 0 ∨ p = 1) :
    _root_.IsConnected (derivedSupp E) := by
  refine ⟨Set.nonempty_iff_ne_empty.2 fun h ↦ hE0 ((isZero_iff_derivedSupp_eq_empty E).2 h), ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro S T hS hT hST hdisj
  by_contra hne
  push Not at hne
  have hcl := isClosed_derivedSupp hE
  obtain ⟨x, hx, hxS⟩ := Set.not_subset.1 hne.1
  obtain ⟨y, hy, hyT⟩ := Set.not_subset.1 hne.2
  obtain ⟨E₁, E₂, h₁, h₂, ⟨e⟩⟩ := exists_iso_biprod_of_derivedSupp_eq_union hE
    (hcl.inter hS) (hcl.inter hT) ⟨y, hy, (hST hy).resolve_right hyT⟩
    ⟨x, hx, (hST hx).resolve_left hxS⟩
    (Set.disjoint_iff_inter_eq_empty.2 (by rw [← Set.inter_inter_distrib_left, hdisj]))
    (by rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 hST])
  rcases hid (.of (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv))
    (End.ext (by simp))
    with h | h
  · replace h : e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv = 0 := congrArg End.asHom h
    refine h₁ ((IsZero.iff_id_eq_zero _).2 ?_)
    simpa using congr(biprod.inl ≫ e.inv ≫ $h ≫ e.hom ≫ biprod.fst)
  · replace h : e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv = 𝟙 E := congrArg End.asHom h
    refine h₂ ((IsZero.iff_id_eq_zero _).2 ?_)
    simpa using congr(biprod.inr ≫ e.inv ≫ $h ≫ e.hom ≫ biprod.snd).symm

end AlgebraicGeometry.Scheme.Modules
