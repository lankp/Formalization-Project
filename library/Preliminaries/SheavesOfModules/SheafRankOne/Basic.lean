/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafRankOne/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SheafDescent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Geometry.RingedSpace.Basic
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# An invertible sheaf of modules is finite locally free of rank one when the stalks are local

## Main definitions

* `DCAG.SheafRankOne.contract`: contraction of `L` against a section `n` of `N` over `U`, along a
  morphism `η : L ⊗ N ⟶ 𝒪` of presheaves of modules: the `𝒪(U)`-linear map `l ↦ η_U(l ⊗ n)`.
* `DCAG.SheafRankOne.pairLeft`: Pairing against a fixed section `m` of `L`: the `𝒪(U)`-linear map
  `L(U) ⊗ N(U) → L(U)`, `l ⊗ n ↦ η_U(m ⊗ n) • l`.
* `DCAG.SheafRankOne.contractEquiv`: the contraction of `bijective_contract`, promoted to a linear
  equivalence `L(V) ≃ₗ 𝒪(V)`.
* `DCAG.SheafRankOne.trivialization`: the sectionwise trivialization.
* `DCAG.SheafRankOne.overIso`: a sectionwise trivialization over `V` is an isomorphism of sheaves of
  modules on the slice site.

## Main results

* `DCAG.SheafRankOne.map_contract`: contraction commutes with restriction: restricting the value of
  a contraction is the contraction of the restrictions.
* `DCAG.SheafRankOne.isUnit_contract_map`: a unit value of a contraction stays a unit after
  restriction: ring maps preserve units, and `map_contract` identifies the restricted value with the
  contraction of the restrictions.
* `DCAG.SheafRankOne.pairLeft_tmul`: `pairLeft` computed on a pure tensor.
* `DCAG.SheafRankOne.surjective_contract`: contraction against a section with a unit value is
  surjective, stably under restriction.
* `DCAG.SheafRankOne.eq_zero_of_contract_eq_zero`: contraction against a section with a unit value
  is injective, stably under restriction.
* `DCAG.SheafRankOne.bijective_contract`: contraction against a section with a unit value is
  bijective, over every restriction: the two halves are `surjective_contract` and
  `eq_zero_of_contract_eq_zero`.
* `DCAG.SheafRankOne.isSeparated_val`: the underlying presheaf of abelian groups of a sheaf of
  modules is separated: two sections agreeing on a covering are equal.
* `DCAG.SheafRankOne.exists_localIso_of_isInvertible`: What sheaf-level invertibility supplies.
* `DCAG.SheafRankOne.isLocallyTrivial_of_trivialization`: a sheaf of modules sectionwise trivial on
  a family of objects covering the terminal object is locally trivial in the sense of
  `DCAG.SheafOfModules.Invertible.IsLocallyTrivial`.
* `DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_trivialization`: a sheaf of modules
  sectionwise trivial on a family covering the terminal object is finite locally free of rank one.
* `DCAG.SheafRankOne.exists_isUnit_contract`: the one place the stalk hypothesis is used.
* `DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible`: an invertible sheaf of modules on
  a locally ringed space is trivial on an open covering.
* `DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible`: an invertible sheaf of modules
  on a locally ringed space is finite locally free of rank one.
* `DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme`: an invertible sheaf of
  modules on a scheme is finite locally free of rank one.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct TopologicalSpace
  DCAG.SheafOfModules.TensorSheafification
open DCAG (ringPresheaf)
open AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open DCAG.SheafOfModules (IsInvertible tensorLeftFunctorUniversal)

universe v u w

namespace DCAG.SheafRankOne

section Sections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}} {L N : PresheafOfModulesOfCommRing.{w} 𝒪}

/-- Contraction of `L` against a section `n` of `N` over `U`, along a morphism `η : L ⊗ N ⟶ 𝒪` of
presheaves of modules: the `𝒪(U)`-linear map `l ↦ η_U(l ⊗ n)`. -/
noncomputable def contract (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    (U : Cᵒᵖ) (n : N.obj U) : L.obj U →ₗ[𝒪.obj U] 𝒪.obj U :=
  (η.app U).hom ∘ₗ (TensorProduct.mk (𝒪.obj U) (L.obj U) (N.obj U)).flip n

/-- Contraction commutes with restriction: restricting the value of a contraction is the contraction
of the restrictions. -/
theorem map_contract (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : N.obj U) (l : L.obj U) :
    𝒪.map f (contract η U n l) = contract η V (N.map f n) (L.map f l) :=
  (PresheafOfModules.naturality_apply η f (l ⊗ₜ[𝒪.obj U] n)).symm

/-- A unit value of a contraction stays a unit after restriction: ring maps preserve units, and
`map_contract` identifies the restricted value with the contraction of the restrictions. -/
theorem isUnit_contract_map (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : N.obj U) (m : L.obj U) (hu : IsUnit (contract η U n m)) :
    IsUnit (contract η V (N.map f n) (L.map f m)) :=
  map_contract η f n m ▸ hu.map (𝒪.map f).hom

/-- Pairing against a fixed section `m` of `L`: the `𝒪(U)`-linear map `L(U) ⊗ N(U) → L(U)`, `l ⊗ n ↦
η_U(m ⊗ n) • l`. -/
noncomputable def pairLeft (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    (U : Cᵒᵖ) (m : L.obj U) :
    (L.obj U) ⊗[𝒪.obj U] (N.obj U) →ₗ[𝒪.obj U] L.obj U :=
  (TensorProduct.rid (𝒪.obj U) (L.obj U)).toLinearMap ∘ₗ
    LinearMap.lTensor (L.obj U)
      ((η.app U).hom ∘ₗ TensorProduct.mk (𝒪.obj U) (L.obj U) (N.obj U) m)

/-- `pairLeft` computed on a pure tensor. -/
theorem pairLeft_tmul (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    (U : Cᵒᵖ) (m : L.obj U) (l : L.obj U) (n : N.obj U) :
    pairLeft η U m (l ⊗ₜ n) = contract η U n m • l := by
  simp only [pairLeft, contract, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rfl

/-- Contraction against a section with a unit value is surjective, stably under restriction. -/
theorem surjective_contract (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : N.obj U) (m : L.obj U) (hu : IsUnit (contract η U n m)) :
    Function.Surjective (contract η V (N.map f n)) :=
  LinearMap.range_eq_top.mp (Ideal.eq_top_of_isUnit_mem _
    (LinearMap.mem_range.mpr ⟨L.map f m, (map_contract η f n m).symm⟩)
    (hu.map (𝒪.map f).hom))

/-- Contraction against a section with a unit value is injective, stably under restriction. -/
theorem eq_zero_of_contract_eq_zero
    (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    (hinj : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).map η))
    (hsep : Presheaf.IsSeparated J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).obj L))
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : N.obj U) (m : L.obj U) (hu : IsUnit (contract η U n m))
    (l : L.obj V) (hl : contract η V (N.map f n) l = 0) : l = 0 := by
  have hS := hinj.equalizerSieve_mem (l ⊗ₜ[𝒪.obj V] (N.map f n)) 0 (by
    rw [map_zero]
    exact hl)
  refine hsep V.unop _ hS l 0 fun W g hg ↦ ?_
  have hg' : (L ⊗ N).map g.op (l ⊗ₜ[𝒪.obj V] (N.map f n))
      = (L ⊗ N).map g.op (0 : (L ⊗ N).obj V) := hg
  have h0 : (L ⊗ N).map g.op (l ⊗ₜ[𝒪.obj V] (N.map f n)) = 0 := by
    rw [hg', map_zero]
  have hum : IsUnit (contract η (op W) (N.map g.op (N.map f n)) (L.map g.op (L.map f m))) :=
    isUnit_contract_map η g.op (N.map f n) (L.map f m) (isUnit_contract_map η f n m hu)
  have h1 : contract η (op W) (N.map g.op (N.map f n)) (L.map g.op (L.map f m)) •
      L.map g.op l = 0 :=
    (pairLeft_tmul η (op W) (L.map g.op (L.map f m)) (L.map g.op l)
        (N.map g.op (N.map f n))).symm.trans
      ((congrArg (pairLeft η (op W) (L.map g.op (L.map f m))) h0).trans
        (map_zero (pairLeft η (op W) (L.map g.op (L.map f m)))))
  rw [map_zero]
  change L.map g.op l = 0
  exact hum.smul_left_cancel.mp (h1.trans (smul_zero _).symm)

/-- Contraction against a section with a unit value is bijective, over every restriction: the two
halves are `surjective_contract` and `eq_zero_of_contract_eq_zero`. -/
theorem bijective_contract
    (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    (hinj : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).map η))
    (hsep : Presheaf.IsSeparated J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).obj L))
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : N.obj U) (m : L.obj U) (hu : IsUnit (contract η U n m)) :
    Function.Bijective (contract η V (N.map f n)) :=
  ⟨fun a b hab ↦ sub_eq_zero.mp (eq_zero_of_contract_eq_zero η hinj hsep f n m hu (a - b)
      (by rw [map_sub, hab, sub_self])),
    surjective_contract η f n m hu⟩

/-- The contraction of `bijective_contract`, promoted to a linear equivalence `L(V) ≃ₗ 𝒪(V)`. -/
noncomputable def contractEquiv
    (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪))
    (hinj : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).map η))
    (hsep : Presheaf.IsSeparated J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).obj L))
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : N.obj U) (m : L.obj U) (hu : IsUnit (contract η U n m)) :
    L.obj V ≃ₗ[𝒪.obj V] 𝒪.obj V :=
  .ofBijective _ (bijective_contract η hinj hsep f n m hu)

end Sections

section Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules

/-- The underlying presheaf of abelian groups of a sheaf of modules is separated: two sections
agreeing on a covering are equal. -/
@[sga "2 XIV 1.8.2.1" "special case"]
theorem isSeparated_val (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    Presheaf.IsSeparated J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).obj L.val) :=
  L.isSheaf.isSeparated

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- What sheaf-level invertibility supplies. -/
theorem exists_localIso_of_isInvertible (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
    [IsInvertible 𝒪 h𝒪 L] :
    ∃ (N : PresheafOfModulesOfCommRing.{w} 𝒪)
      (η : (L.val : PresheafOfModulesOfCommRing.{w} 𝒪) ⊗ N ⟶
        𝟙_ (PresheafOfModulesOfCommRing.{w} 𝒪)),
      J.W ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).map η) := by
  let F := (DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj L
  have hF : F.IsEquivalence := inferInstance
  obtain ⟨M, ⟨e⟩⟩ : ∃ M, Nonempty (F.obj M ≅ SheafOfModules.unit (structureSheaf 𝒪 h𝒪)) :=
    ⟨_, ⟨F.objObjPreimageIso _⟩⟩
  have h1 : IsIso ((sheafify 𝒪 h𝒪).map ((tensorLeftFunctorUniversal 𝒪 h𝒪 L).ι.app M)) :=
    (DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff
      (R := ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩) _).1
      (DCAG.SheafOfModules.Tensor.sheafification_map_unit_isIso _ _)
  have h3 : IsIso ((sheafify 𝒪 h𝒪).map e.hom.val) :=
    inferInstanceAs (IsIso ((sheafify 𝒪 h𝒪).mapIso
      ((SheafOfModules.forget (structureSheaf 𝒪 h𝒪)).mapIso e)).hom)
  have hEq := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
    (J := J) (𝟙 (structureSheaf 𝒪 h𝒪).obj)
  refine ⟨M.val, (tensorLeftFunctorUniversal 𝒪 h𝒪 L).ι.app M ≫ e.hom.val, ?_⟩
  refine (MorphismProperty.inverseImage_iff J.W
    (PresheafOfModules.toPresheaf (ringPresheaf 𝒪)) _).1 ?_
  change J.W.inverseImage (PresheafOfModules.toPresheaf (structureSheaf 𝒪 h𝒪).obj) _
  refine MorphismProperty.comp_mem _ _ _ ?_ ?_
  all_goals rw [hEq]
  exacts [h1, h3]

end Invertible

section Trivializations

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v w}) (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules

variable {L N : PresheafOfModulesOfCommRing.{max u v w} 𝒪}

/-- The sectionwise trivialization. -/
noncomputable def trivialization
    (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{max u v w} 𝒪))
    (hinj : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).map η))
    (hsep : Presheaf.IsSeparated J
      ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).obj L))
    {V : C} (n : N.obj (op V)) (m : L.obj (op V)) (hu : IsUnit (contract η (op V) n m)) :
    DCAG.SheafDescent.Trivialization 𝒪 L V where
  θ W h := contractEquiv η hinj hsep h.op n m hu
  θ_naturality {W W'} h h' x := by
    change contract η (op W') (N.map (h' ≫ h).op n) (L.map h'.op x)
      = 𝒪.map h'.op (contract η (op W) (N.map h.op n) x)
    rw [op_comp, PresheafOfModules.map_comp_apply]
    exact (map_contract η h'.op (N.map h.op n) x).symm

/-- A sectionwise trivialization over `V` is an isomorphism of sheaves of modules on the slice site.
-/
noncomputable def overIso (M : SheafOfModules.{max u v w} (structureSheaf 𝒪 h𝒪)) {V : C}
    (t : DCAG.SheafDescent.Trivialization 𝒪 M.val V) :
    M.over V ≅ SheafOfModules.unit ((structureSheaf 𝒪 h𝒪).over V) :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk (fun Y ↦ (t.θ Y.unop.left Y.unop.hom).toModuleIso)
      (fun {Y _} f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        have h := t.θ_naturality (unop Y).hom f.unop.left x
        rw [Over.w f.unop] at h
        exact h)))

/-- A sheaf of modules sectionwise trivial on a family of objects covering the terminal object is
locally trivial in the sense of `DCAG.SheafOfModules.Invertible.IsLocallyTrivial`. -/
theorem isLocallyTrivial_of_trivialization
    (M : SheafOfModules.{max u v w} (structureSheaf 𝒪 h𝒪)) {I : Type u} {Y : I → C}
    (hY : J.CoversTop Y) (t : ∀ i, DCAG.SheafDescent.Trivialization 𝒪 M.val (Y i)) :
    DCAG.SheafOfModules.Invertible.IsLocallyTrivial M :=
  ⟨I, Y, hY, fun i ↦ ⟨overIso 𝒪 h𝒪 M (t i)⟩⟩

variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v w}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v w}]

/-- A sheaf of modules sectionwise trivial on a family covering the terminal object is finite
locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_trivialization
    (M : SheafOfModules.{max u v w} (structureSheaf 𝒪 h𝒪)) {I : Type u} {Y : I → C}
    (hY : J.CoversTop Y) (t : ∀ i, DCAG.SheafDescent.Trivialization 𝒪 M.val (Y i)) :
    IsFiniteLocallyFreeOfRank M 1 :=
  have := isLocallyTrivial_of_trivialization 𝒪 h𝒪 M hY t
  DCAG.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial M

end Trivializations

section RingedSpace

open AlgebraicGeometry

variable {X : RingedSpace.{u, u}} {L N : PresheafOfModulesOfCommRing.{u} X.presheaf}

/-- The one place the stalk hypothesis is used. -/
theorem exists_isUnit_contract
    (η : L ⊗ N ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{u} X.presheaf))
    (hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf (ringPresheaf X.presheaf)).map η))
    (x : X) [IsLocalRing (X.presheaf.stalk x)] :
    ∃ (V : Opens X) (_ : x ∈ V) (n : N.obj (op V)) (m : L.obj (op V)),
      IsUnit (contract η (op V) n m) := by
  obtain ⟨V₀, f, ⟨t, ht⟩, hxV₀⟩ := (Opens.mem_grothendieckTopology _).1
    (hsurj.imageSieve_mem (1 : (ringPresheaf X.presheaf).obj (op ⊤))) x (Opens.mem_top x)
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
  have ht'' : (η.app (op V₀)).hom t = (1 : X.presheaf.obj (op V₀)) :=
    ht.trans (PresheafOfModules.unit_map_one _ f.op)
  have ht' : (1 : X.presheaf.obj (op V₀)) = ∑ i ∈ S, contract η (op V₀) i.2 i.1 := by
    rw [← ht'', hS]
    exact map_sum (η.app (op V₀)).hom _ S
  have hsum : IsUnit (∑ i ∈ S, X.presheaf.germ V₀ x hxV₀ (contract η (op V₀) i.2 i.1)) := by
    rw [← map_sum, ← ht', map_one]
    exact isUnit_one
  obtain ⟨⟨m, n⟩, -, hu⟩ := IsLocalRing.exists_of_isUnit_sum hsum
  obtain ⟨V, i, hxV, hu'⟩ := X.isUnit_res_of_isUnit_germ V₀ _ x hxV₀ hu
  exact ⟨V, hxV, N.map i.op n, L.map i.op m, map_contract η i.op n m ▸ hu'⟩

/-- An invertible sheaf of modules on a locally ringed space is trivial on an open covering. -/
theorem exists_cover_trivialization_of_isInvertible
    (h𝒪 : Presheaf.IsSheaf (Opens.grothendieckTopology X) (ringPresheaf X.presheaf))
    (M : SheafOfModules.{u} (structureSheaf X.presheaf h𝒪)) [IsInvertible X.presheaf h𝒪 M]
    [∀ x : X, IsLocalRing (X.presheaf.stalk x)] :
    ∃ V : X → Opens X, iSup V = ⊤ ∧
      ∀ x, Nonempty (DCAG.SheafDescent.Trivialization X.presheaf M.val (V x)) := by
  obtain ⟨N', η, hW⟩ := exists_localIso_of_isInvertible X.presheaf h𝒪 M
  obtain ⟨hinj, hsurj⟩ := ((Opens.grothendieckTopology X).W_iff_isLocallyBijective _).1 hW
  choose V hxV n m hu using fun x : X ↦ exists_isUnit_contract η hsurj x
  exact ⟨V, eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩, fun x ↦
    ⟨trivialization X.presheaf η hinj (isSeparated_val X.presheaf h𝒪 M) (n x) (m x) (hu x)⟩⟩

/-- An invertible sheaf of modules on a locally ringed space is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible
    (h𝒪 : Presheaf.IsSheaf (Opens.grothendieckTopology X) (ringPresheaf X.presheaf))
    (M : SheafOfModules.{u} (structureSheaf X.presheaf h𝒪)) [IsInvertible X.presheaf h𝒪 M]
    [∀ x : X, IsLocalRing (X.presheaf.stalk x)] :
    IsFiniteLocallyFreeOfRank (R := structureSheaf X.presheaf h𝒪) M 1 := by
  obtain ⟨V, hV, t⟩ := exists_cover_trivialization_of_isInvertible h𝒪 M
  exact isFiniteLocallyFreeOfRank_one_of_trivialization X.presheaf h𝒪 M
    ((Opens.coversTop_iff _ V).mpr (TopologicalSpace.IsOpenCover.mk hV)) fun x ↦ (t x).some

end RingedSpace

section Scheme

open AlgebraicGeometry

/-- An invertible sheaf of modules on a scheme is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme (X : Scheme.{u})
    (M : SheafOfModules.{u} X.ringCatSheaf) [IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    IsFiniteLocallyFreeOfRank (R := X.ringCatSheaf) M 1 :=
  isFiniteLocallyFreeOfRank_one_of_isInvertible (X := X.toRingedSpace) X.ringCatSheaf.2 M

end Scheme

end DCAG.SheafRankOne

end
