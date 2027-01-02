/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ImmersionStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct
public import Mathlib.AlgebraicGeometry.FunctionField
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Schemes.GraphSection
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Equiv.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.InvertibleHomologySingle
import SchemeTheory.PropertiesOfSchemes.SectionProduct.StalkGenerator

/-!
# Kernels supported on the graph of an open immersion

Let $Y_1$ and $Y_2$ be schemes over $S$, with $Y_2$ separated, and let $i \colon U \to Y_1$ and
$\phi \colon U \to Y_2$ be open immersions over $S$.  The graph is the morphism
$\gamma = (i, \phi) \colon U \to Y_1 \times_S Y_2$.  At a point $\gamma(u)$, the projections and
$\gamma$ identify the local rings of $Y_1$, of $Y_2$ and of $U$.  If the restriction of an object
$E$ of $D(Y_1 \times_S Y_2)$ to $U \times_S Y_2$ is $\mathbf{R}(\operatorname{id}, \phi)_*
\mathcal{L}[m]$ for an invertible sheaf $\mathcal{L}$, then the stalk of $E$ at $\gamma(u)$ is the
local ring of $U$ in degree $-m$.

## Main results

* `DCAG.FieldKernels.bijective_residue_comp_stalkMap_fst` and
  `DCAG.FieldKernels.bijective_residue_comp_stalkMap_snd`: if the local ring of $U$ at $u$
  is a field, the projections identify it with the residue field of $\gamma(u)$.
* `DCAG.FieldKernels.nonempty_derivedStalk_graphMap_iso`,
  `DCAG.FieldKernels.nonempty_derivedStalk_graphMap_iso_residueField`: the stalk of $E$.
* `DCAG.FieldKernels.existsUnique_addEquiv_graphMap`: isomorphisms of twists of $E$ at
  $\gamma(u)$.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01KS and 00AE.

## Tags

graph, open immersion, stalk, integral transform
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.Duality hiding derivedPullback derivedPushforward
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)

section Stalks

variable [IsOpenImmersion i] [IsOpenImmersion φ] (u : U)

omit [IsOpenImmersion φ] in
/-- The isomorphism `graphStalkEquivFst` is the pullback along the first projection, followed by
that along the graph. -/
theorem graphStalkEquivFst_apply (c) : graphStalkEquivFst w u c =
    ((graphMap w).stalkMap u).hom (((pullback.fst f₁ f₂).stalkMap (graphMap w u)).hom c) := rfl

omit [IsOpenImmersion i] in
/-- The isomorphism `graphStalkEquivSnd` is the pullback along the second projection, followed by
that along the graph. -/
theorem graphStalkEquivSnd_apply (c) : graphStalkEquivSnd w u c =
    ((graphMap w).stalkMap u).hom (((pullback.snd f₁ f₂).stalkMap (graphMap w u)).hom c) := rfl

omit [IsOpenImmersion φ] in
/-- The local ring of $Y_1 \times_S Y_2$ at $\gamma(u)$ maps onto that of $U$ at $u$: the graph of
$\phi$ is an immersion into $U \times_S Y_2$ (Stacks, Tag 01KS), which is open in
$Y_1 \times_S Y_2$. -/
theorem surjective_stalkMap_graphMap :
    Function.Surjective ((graphMap w).stalkMap u).hom := by
  have : IsOpenImmersion (baseChangeInclusion f₁ f₂ i) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (isPullback_baseChangeInclusion f₁ f₂ i).flip inferInstance
  have : IsImmersion (φ.graphSection f₂ w ≫ pullback.fst (i ≫ f₁) f₂) := by
    rw [φ.graphSection_fst]
    infer_instance
  have : IsImmersion (φ.graphSection f₂ w) := .of_comp _ (pullback.fst (i ≫ f₁) f₂)
  have h : φ.graphSection f₂ w ≫ baseChangeInclusion f₁ f₂ i = graphMap w := by
    apply pullback.hom_ext <;> simp [graphMap]
  rw [← h]
  exact Scheme.Hom.stalkMap_surjective _ u

omit [IsOpenImmersion φ] in
/-- If the local ring of $U$ at $u$ is a field, the kernel of the map onto it is the maximal
ideal. -/
theorem ker_stalkMap_graphMap (hu : IsField (U.presheaf.stalk u)) :
    RingHom.ker ((graphMap w).stalkMap u).hom =
      IsLocalRing.maximalIdeal ((pullback f₁ f₂).presheaf.stalk (graphMap w u)) :=
  let := hu.toField
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (K := U.presheaf.stalk u) _
    (surjective_stalkMap_graphMap w u))

omit [IsOpenImmersion φ] in
/-- If the local ring of $U$ at $u$ is a field, the graph induces an isomorphism from the residue
field of $\gamma(u)$ to it. -/
private theorem exists_residueField_graphMap_equiv (hu : IsField (U.presheaf.stalk u)) :
    ∃ e : IsLocalRing.ResidueField ((pullback f₁ f₂).presheaf.stalk (graphMap w u)) ≃+*
        U.presheaf.stalk u,
      ∀ c, e (IsLocalRing.residue _ c) = ((graphMap w).stalkMap u).hom c :=
  ⟨(Ideal.quotEquivOfEq (ker_stalkMap_graphMap w u hu).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_stalkMap_graphMap w u)), fun _ ↦ rfl⟩

omit [IsOpenImmersion φ] in
/-- **Lemma 4.11** (`lem:partner`), (3): if the local ring of $U$ at $u$ is a field, the first
projection identifies the local ring of $Y_1$ at the image of $\gamma(u)$ with the residue field of
$\gamma(u)$.

Source statement: "Moreover, $p_1$ induces an isomorphism from $k(Y_1)$ to the residue field
$\kappa(v_0)$, and $p_2$ induces an isomorphism from $\mathcal{O}_{Y_2,\xi_2}$ to $\kappa(v_0)$." -/
@[paper Lan26n "lem:partner" "(3), the first residue field map"]
theorem bijective_residue_comp_stalkMap_fst (hu : IsField (U.presheaf.stalk u)) :
    Function.Bijective ((IsLocalRing.residue ((pullback f₁ f₂).presheaf.stalk (graphMap w u))).comp
      ((pullback.fst f₁ f₂).stalkMap (graphMap w u)).hom) := by
  obtain ⟨e, he⟩ := exists_residueField_graphMap_equiv w u hu
  refine (e.bijective.of_comp_iff' _).1 ?_
  convert (graphStalkEquivFst w u).bijective using 1
  exact funext fun c ↦ he _

/-- **Lemma 4.11** (`lem:partner`), (3): if the local ring of $U$ at $u$ is a field, the second
projection identifies the local ring of $Y_2$ at the image of $\gamma(u)$ with the residue field of
$\gamma(u)$.

Source statement: "Moreover, $p_1$ induces an isomorphism from $k(Y_1)$ to the residue field
$\kappa(v_0)$, and $p_2$ induces an isomorphism from $\mathcal{O}_{Y_2,\xi_2}$ to $\kappa(v_0)$." -/
@[paper Lan26n "lem:partner" "(3), the second residue field map"]
theorem bijective_residue_comp_stalkMap_snd (hu : IsField (U.presheaf.stalk u)) :
    Function.Bijective ((IsLocalRing.residue ((pullback f₁ f₂).presheaf.stalk (graphMap w u))).comp
      ((pullback.snd f₁ f₂).stalkMap (graphMap w u)).hom) := by
  obtain ⟨e, he⟩ := exists_residueField_graphMap_equiv w u hu
  refine (e.bijective.of_comp_iff' _).1 ?_
  convert (graphStalkEquivSnd w u).bijective using 1
  exact funext fun c ↦ he _

/-- **Lemma 4.11** (`lem:partner`), (3): if the local ring of $U$ at $u$ is a field, the
isomorphisms from the local rings of $Y_1$ and $Y_2$ to that of $U$ are compatible with the maps to
the residue field of $\gamma(u)$.

Source statement: "Furthermore, the isomorphism of (2), followed by the first of these isomorphisms,
is the second." -/
@[paper Lan26n "lem:partner" "(3), the compatibility"]
theorem residue_stalkMap_snd_eq (hu : IsField (U.presheaf.stalk u)) (c) :
    IsLocalRing.residue _ (((pullback.snd f₁ f₂).stalkMap (graphMap w u)).hom
        ((graphStalkEquivSnd w u).symm (graphStalkEquivFst w u c))) =
      IsLocalRing.residue _ (((pullback.fst f₁ f₂).stalkMap (graphMap w u)).hom c) := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← ker_stalkMap_graphMap w u hu,
    RingHom.mem_ker, map_sub, sub_eq_zero, ← graphStalkEquivSnd_apply, ← graphStalkEquivFst_apply,
    RingEquiv.apply_symm_apply]

section Kernel

variable [IsSeparated f₂] {E : DerivedCategory (pullback f₁ f₂).Modules} {L : U.Modules} {m : ℤ}

omit [IsOpenImmersion φ] in
/-- **The stalk of a kernel supported on a graph.**  If the restriction of $E$ to $U \times_S Y_2$
is $\mathbf{R}(\operatorname{id}, \phi)_*\mathcal{L}[m]$ for an invertible sheaf $\mathcal{L}$,
then the stalk of $E$ at $\gamma(u)$ is $\mathcal{O}_{U,u}[m]$, with scalars restricted along the
homomorphism of local rings. -/
theorem nonempty_derivedStalk_graphMap_iso
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj
        (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧)) :
    Nonempty ((derivedStalkFunctor (graphMap w u)).obj E ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        ((ModuleCat.restrictScalars.{u, u, u} ((graphMap w).stalkMap u).hom).obj
          (ModuleCat.of _ (U.presheaf.stalk u))))⟦m⟧) := by
  have : IsOpenImmersion (baseChangeInclusion f₁ f₂ i) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (isPullback_baseChangeInclusion f₁ f₂ i).flip inferInstance
  obtain ⟨j⟩ := nonempty_derivedStalk_iso_single_shift (φ.graphSection f₂ w)
    (baseChangeInclusion f₁ f₂ i) u e
  have : DCAG.Ample.IsInvertibleModule U L := hL
  obtain ⟨g, hg, hg'⟩ := AlgebraicGeometry.Scheme.Modules.exists_generator_stalk L u
  let g₀ : (modulesStalkFunctor U u).obj L := g
  have hg₀ (r : U.presheaf.stalk u) (h : r • g₀ = 0) : r = 0 := hg' r h
  let e' : U.presheaf.stalk u ≃ₗ[U.presheaf.stalk u]
      (modulesStalkFunctor U u).obj L :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton (U.presheaf.stalk u) _ g₀)
      ⟨(injective_iff_map_eq_zero _).mpr hg₀, fun x ↦ (hg x).imp fun _ h ↦ h.symm⟩
  rw [← graphSection_baseChangeInclusion w]
  exact ⟨j ≪≫ (shiftFunctor _ m).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
    ((ModuleCat.restrictScalars.{u, u, u} _).mapIso e'.symm.toModuleIso))⟩

omit [IsOpenImmersion φ] in
/-- If moreover the local ring of $U$ at $u$ is a field, then the stalk of $E$ at $\gamma(u)$ is
$\kappa(\gamma(u))[m]$. -/
theorem nonempty_derivedStalk_graphMap_iso_residueField (hu : IsField (U.presheaf.stalk u))
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj
        (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧)) :
    Nonempty ((derivedStalkFunctor (graphMap w u)).obj E ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of ((pullback f₁ f₂).presheaf.stalk (graphMap w u)) (IsLocalRing.ResidueField
          ((pullback f₁ f₂).presheaf.stalk (graphMap w u)))))⟦m⟧) := by
  obtain ⟨j⟩ := nonempty_derivedStalk_graphMap_iso w u hL e
  let A := (pullback f₁ f₂).presheaf.stalk (graphMap w u)
  let g : A →ₗ[A] (ModuleCat.restrictScalars.{u, u, u} ((graphMap w).stalkMap u).hom).obj
      (ModuleCat.of _ (U.presheaf.stalk u)) :=
    { toFun := ((graphMap w).stalkMap u).hom
      map_add' := map_add _
      map_smul' := fun a b ↦ map_mul ((graphMap w).stalkMap u).hom a b }
  have hg : IsLocalRing.maximalIdeal A = LinearMap.ker g := (ker_stalkMap_graphMap w u hu).symm
  let t' := ((Submodule.quotEquivOfEq _ _ hg).trans
    (g.quotKerEquivOfSurjective (surjective_stalkMap_graphMap w u))).symm.toModuleIso
  exact ⟨j ≪≫ (shiftFunctor _ m).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso t')⟩

/-- The cohomology of a module placed in degree $-m$. -/
private def homologyShiftSingleIso {A : Type u} [CommRing A] (M : ModuleCat.{u} A) (m : ℤ) :
    (DerivedCategory.homologyFunctor _ (-m)).obj
      (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)⟦m⟧) ≅ M :=
  (DerivedCategory.homologyFunctor _ (-m)).mapIso
      (((DerivedCategory.singleFunctors _).shiftIso m (-m) 0 (by lia)).app M) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-m)).app M

omit [IsOpenImmersion φ] in
/-- The stalk at $\gamma(u)$ of a kernel supported on a graph has cohomology only in
degree $-m$. -/
theorem isZero_homology_derivedStalk_graphMap
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj
        (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧)) {n : ℤ}
    (hn : n ≠ -m) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((derivedStalkFunctor (graphMap w u)).obj E)) := by
  obtain ⟨j⟩ := nonempty_derivedStalk_graphMap_iso w u hL e
  let j' := j ≪≫ ((DerivedCategory.singleFunctors _).shiftIso m (-m) 0 (by lia)).app _
  exact ((Dualizing.exists_iso_single_iff_homology _ _ _).1 ⟨j'⟩).1 n hn

omit [IsOpenImmersion φ] in
/-- If the local ring of $U$ at $u$ is a field, then $H^{-m}$ of the stalk of $E$ at $\gamma(u)$ is
isomorphic to $\kappa(\gamma(u))$: it has dimension one, and the maximal ideal acts as zero. -/
theorem nonempty_homology_derivedStalk_graphMap_linearEquiv (hu : IsField (U.presheaf.stalk u))
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj
        (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧)) :
    Nonempty ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((pullback f₁ f₂).presheaf.stalk (graphMap w u))) (-m)).obj
        ((derivedStalkFunctor (graphMap w u)).obj E)
      ≃ₗ[(pullback f₁ f₂).presheaf.stalk (graphMap w u)]
        IsLocalRing.ResidueField ((pullback f₁ f₂).presheaf.stalk (graphMap w u))) := by
  obtain ⟨j⟩ := nonempty_derivedStalk_graphMap_iso_residueField w u hu hL e
  exact ⟨((DerivedCategory.homologyFunctor _ (-m)).mapIso j ≪≫
    homologyShiftSingleIso _ m).toLinearEquiv⟩

omit [IsOpenImmersion φ] in
/-- If the local ring of $U$ at $u$ is a field, the maximal ideal of $\gamma(u)$ acts as zero on
$H^{-m}$ of the stalk of $E$ at $\gamma(u)$. -/
theorem smul_homology_derivedStalk_graphMap_eq_zero (hu : IsField (U.presheaf.stalk u))
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj
        (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧))
    {a : (pullback f₁ f₂).presheaf.stalk (graphMap w u)} (ha : a ∈ IsLocalRing.maximalIdeal _)
    (x : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((pullback f₁ f₂).presheaf.stalk (graphMap w u))) (-m)).obj
      ((derivedStalkFunctor (graphMap w u)).obj E)) : a • x = 0 := by
  obtain ⟨t⟩ := nonempty_homology_derivedStalk_graphMap_linearEquiv w u hu hL e
  refine t.injective ?_
  rw [map_smul, map_zero, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
    (IsLocalRing.residue_eq_zero_iff a).mpr ha, zero_mul]

/-- **Isomorphisms of twists of a kernel supported on a graph.**  Let $\mathcal{M}_1$ and
$\mathcal{M}_2$ be modules on $Y_1$ and $Y_2$ whose stalks at the projections of $v = \gamma(u)$
are free of rank one.  Then every isomorphism $\theta$ from
$E \otimes^{\mathbf{L}} \mathbf{L}p_1^*\mathcal{M}_1$ to
$E \otimes^{\mathbf{L}} \mathbf{L}p_2^*\mathcal{M}_2$ is on $H^{-m}$ of the stalks at $v$ the
product of the identity of $H^{-m}(E_v)$ with a unique isomorphism $\psi$ of the stalks of
$\mathcal{M}_1$ and $\mathcal{M}_2$, linear along the isomorphism of the local rings. -/
theorem existsUnique_addEquiv_graphMap [IsLocallyNoetherian (pullback f₁ f₂)]
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj
        (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧))
    {M₁ : Y₁.Modules} {M₂ : Y₂.Modules}
    (e₁ : Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w u))
      ≃ₗ[Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w u))]
        (modulesStalkFunctor Y₁ (pullback.fst f₁ f₂ (graphMap w u))).obj M₁)
    (e₂ : Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w u))
      ≃ₗ[Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w u))]
        (modulesStalkFunctor Y₂ (pullback.snd f₁ f₂ (graphMap w u))).obj M₂)
    (θ : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
          ((derivedPullback (pullback.fst f₁ f₂)).obj
            ((DerivedCategory.singleFunctor _ 0).obj M₁)) ≅
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
          ((derivedPullback (pullback.snd f₁ f₂)).obj ((DerivedCategory.singleFunctor _ 0).obj M₂)))
            :
    ∃! ψ : (modulesStalkFunctor Y₁ (pullback.fst f₁ f₂ (graphMap w u))).obj M₁ ≃+
        (modulesStalkFunctor Y₂ (pullback.snd f₁ f₂ (graphMap w u))).obj M₂,
      (∀ c x, ψ (c • x) = (graphStalkEquivSnd w u).symm (graphStalkEquivFst w u c) • ψ x) ∧
      ∀ a x, (DerivedCategory.homologyFunctor _ (-m + 0)).map
          ((derivedStalkFunctor (graphMap w u)).map θ.hom)
            ((pullback.fst f₁ f₂).stalkProduct (graphMap w u) E M₁ (-m) a x) =
        (pullback.snd f₁ f₂).stalkProduct (graphMap w u) E M₂ (-m) a (ψ x) := by
  obtain ⟨j⟩ := nonempty_derivedStalk_graphMap_iso w u hL e
  let A := (pullback f₁ f₂).presheaf.stalk (graphMap w u)
  let g := ((graphMap w).stalkMap u).hom
  let N := (ModuleCat.restrictScalars.{u, u, u} g).obj (ModuleCat.of _ (U.presheaf.stalk u))
  let t : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-m)).obj
      ((derivedStalkFunctor (graphMap w u)).obj E) ≃ₗ[A] N :=
    ((DerivedCategory.homologyFunctor _ (-m)).mapIso j ≪≫
      homologyShiftSingleIso N m).toLinearEquiv
  let g' : A →ₗ[A] N :=
    { toFun := g
      map_add' := map_add g
      map_smul' := map_mul g }
  have : _root_.IsNoetherian A N := isNoetherian_of_surjective g'
    (LinearMap.range_eq_top.mpr (surjective_stalkMap_graphMap w u))
  have : _root_.IsNoetherian A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-m)).obj
      ((derivedStalkFunctor (graphMap w u)).obj E)) := isNoetherian_of_linearEquiv t.symm
  let s (y : U.presheaf.stalk u) : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-m)).obj
      ((derivedStalkFunctor (graphMap w u)).obj E) := t.symm y
  have hs (a : A) (y : U.presheaf.stalk u) : a • s y = s (g a * y) := (t.symm.map_smul a y).symm
  have hb : Function.Bijective s := t.symm.bijective
  refine Scheme.Hom.existsUnique_addEquiv_stalkProduct (graphMap w u) (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) E ((graphStalkEquivFst w u).trans (graphStalkEquivSnd w u).symm)
    (e₀ := s 1) ?_ (fun c x ↦ ?_) e₁ e₂ θ
  · convert hb.comp (graphStalkEquivFst w u).bijective using 1
    funext c
    exact (hs _ _).trans (congrArg s (mul_one (graphStalkEquivFst w u c)))
  · obtain ⟨y, rfl⟩ := hb.2 x
    rw [hs, hs]
    exact congrArg (fun z ↦ s (z * y))
      ((graphStalkEquivSnd w u).apply_symm_apply (graphStalkEquivFst w u c)).symm

end Kernel

end Stalks

end DCAG.FieldKernels
