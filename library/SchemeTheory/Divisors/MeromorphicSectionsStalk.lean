/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.Divisors.Meromorphic.Denominators
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.ModuleValued
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.Reflexive.HullExtensionUniqueness
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic

/-!
# Embeddings into the sheaf of meromorphic sections

Let `X` be an integral scheme with generic point `ξ` and `E` a quasi-coherent module. The sheaf
`𝒦_X(E) = E ⊗ 𝒦_X` of meromorphic sections of `E` is the constant sheaf `E_ξ`
([Stacks, Tag 01X5]). A linear map `F_ξ ⟶ E_ξ` of stalks at `ξ` therefore defines a morphism
`F ⟶ 𝒦_X(E)`; it is a monomorphism when `F` is quasi-coherent and torsion free and the map of
stalks is injective.

## Main definitions

* `AlgebraicGeometry.genericStalkSection`: the section of `𝒦_X(E)` given by an element of `E_ξ`.
* `AlgebraicGeometry.homOfStalkMap`: the morphism `F ⟶ 𝒦_X(E)` given by a map `F_ξ ⟶ E_ξ`.

## Main results

* `AlgebraicGeometry.mono_homOfStalkMap`: it is a monomorphism for `F` quasi-coherent and torsion
  free and an injective map of stalks.
* `AlgebraicGeometry.mono_toMeromorphicSections`: `E ⟶ 𝒦_X(E)` is a monomorphism for `E` torsion
  free.

## References

* [Stacks Project, Tag 01X5](https://stacks.math.columbia.edu/tag/01X5)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.GenericPointDecomposition (meromorphicSections)
open DCAG.AlgebraicGeometry.ReflexiveModules

noncomputable section

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X]

/-! ### Sections given by elements of the generic stalk -/

section

variable (E : X.Modules) [E.IsQuasicoherent]

/-- The section over `V` of the sheaf `𝒦_X(E)` of meromorphic sections given by an element of the
stalk of `E` at the generic point: the constant section, under AxiomMath's
`meromorphicSectionSheafIsoConstant` ([Stacks, Tag 01X5]). -/
def genericStalkSection (V : X.Opens) (m : E.presheaf.stalk (genericPoint X)) :
    (meromorphicSections X E).val.obj (op V) :=
  (meromorphicSectionSheafIsoConstant X E).val.inv.val.app (op V)
    (constantGenericStalkModuleSection X E V m)

/-- `genericStalkSection` corresponds to the constant section. -/
theorem isoConstant_genericStalkSection (V : X.Opens) (m : E.presheaf.stalk (genericPoint X)) :
    (meromorphicSectionSheafIsoConstant X E).val.hom.val.app (op V) (genericStalkSection E V m) =
      constantGenericStalkModuleSection X E V m :=
  congrArg (fun g ↦ g.val.app (op V) (constantGenericStalkModuleSection X E V m))
    (meromorphicSectionSheafIsoConstant X E).val.inv_hom_id

/-- The identification of `𝒦_X(E)` with the constant sheaf is injective on sections. -/
theorem isoConstant_app_injective (V : X.Opens) : Function.Injective
    ((meromorphicSectionSheafIsoConstant X E).val.hom.val.app (op V)) :=
  Function.LeftInverse.injective
    (g := (meromorphicSectionSheafIsoConstant X E).val.inv.val.app (op V)) fun x ↦
    congrArg (fun g ↦ g.val.app (op V) x) (meromorphicSectionSheafIsoConstant X E).val.hom_inv_id

/-- Over an open set containing the generic point, distinct elements of `E_ξ` give distinct sections
of `𝒦_X(E)`. -/
theorem genericStalkSection_injective (V : X.Opens) (hV : genericPoint X ∈ V) :
    Function.Injective (genericStalkSection E V) := fun a b h ↦
  (constantGenericStalkModuleSection_bijective X E V hV).1 <|
    (isoConstant_genericStalkSection E V a).symm.trans <|
      (congrArg ((meromorphicSectionSheafIsoConstant X E).val.hom.val.app (op V)) h).trans
        (isoConstant_genericStalkSection E V b)

/-- `genericStalkSection` is additive. -/
theorem genericStalkSection_add (V : X.Opens) (m n : E.presheaf.stalk (genericPoint X)) :
    genericStalkSection E V (m + n) = genericStalkSection E V m + genericStalkSection E V n :=
  (congrArg _ (constantGenericStalkModuleSection_add X E V m n)).trans
    (((meromorphicSectionSheafIsoConstant X E).val.inv.val.app (op V)).hom.map_add
      (constantGenericStalkModuleSection X E V m) (constantGenericStalkModuleSection X E V n))

/-- `genericStalkSection` is compatible with restriction. -/
theorem map_genericStalkSection {U V : X.Opens} (i : V ⟶ U)
    (m : E.presheaf.stalk (genericPoint X)) :
    (meromorphicSections X E).val.map i.op (genericStalkSection E U m) =
      genericStalkSection E V m := by
  have h := PresheafOfModules.naturality_apply
    (meromorphicSectionSheafIsoConstant X E).val.inv.val i.op
    (constantGenericStalkModuleSection X E U m)
  refine h.symm.trans ?_
  exact congrArg _ (constantGenericStalkModuleSection_naturality X E i m).symm

/-- `genericStalkSection` is linear over the sections of `𝒪_X`, which act on `E_ξ` through their
germs. -/
theorem genericStalkSection_smul (V : X.Opens) (hV : genericPoint X ∈ V) (r : Γ(X, V))
    (m : E.presheaf.stalk (genericPoint X)) :
    genericStalkSection E V (X.presheaf.germ V _ hV r • m) =
      (show X.ringCatSheaf.obj.obj (op V) from r) • genericStalkSection E V m := by
  refine isoConstant_app_injective E V ?_
  refine (isoConstant_genericStalkSection E V _).trans
    ((constantGenericStalkModuleSection_smul X E V _ _
      ((totalQuotientSheafIsoConstant X).2 V r hV) m).trans ?_)
  exact (congrArg _ (isoConstant_genericStalkSection E V m).symm).trans
    (((meromorphicSectionSheafIsoConstant X E).val.hom.val.app (op V)).hom.map_smul
      ((X.toTotalQuotientSheaf.hom.app (op V)).hom r) _).symm

/-- The canonical map `E ⟶ 𝒦_X(E)` sends a section to the section given by its germ at the generic
point. -/
theorem toMeromorphicSections_app (V : X.Opens) (hV : genericPoint X ∈ V)
    (x : Γ(E, V)) :
    (show E ⟶ meromorphicSections X E from toMeromorphicSectionSheafAsModule X E).val.app (op V) x =
      genericStalkSection E V (E.presheaf.germ V _ hV x) :=
  isoConstant_app_injective E V <| ((meromorphicSectionSheafIsoConstant X E).2 V x hV).trans
    (isoConstant_genericStalkSection E V _).symm
end

/-! ### The morphism given by a map of generic stalks -/

section

variable (F E : X.Modules) [E.IsQuasicoherent]
  (φ : F.presheaf.stalk (genericPoint X) →ₗ[X.presheaf.stalk (genericPoint X)]
    E.presheaf.stalk (genericPoint X))

open Classical in
/-- The map on sections over `V` of `homOfStalkMap`. -/
def stalkMapSection (V : X.Opens) (x : Γ(F, V)) : Γ(meromorphicSections X E, V) :=
  if h : genericPoint X ∈ V then genericStalkSection E V (φ (F.presheaf.germ V _ h x)) else 0

/-- `stalkMapSection` over an open set containing the generic point. -/
theorem stalkMapSection_of_mem (V : X.Opens) (h : genericPoint X ∈ V) (x : Γ(F, V)) :
    stalkMapSection F E φ V x = genericStalkSection E V (φ (F.presheaf.germ V _ h x)) :=
  dite_eq_left h

/-- `stalkMapSection` is additive. -/
theorem stalkMapSection_add (V : X.Opens) (x y : Γ(F, V)) :
    stalkMapSection F E φ V (x + y) = stalkMapSection F E φ V x + stalkMapSection F E φ V y := by
  by_cases h : genericPoint X ∈ V
  · rw [stalkMapSection_of_mem _ _ _ _ h, stalkMapSection_of_mem _ _ _ _ h,
      stalkMapSection_of_mem _ _ _ _ h, map_add, map_add]
    exact genericStalkSection_add E V _ _
  · have := subsingleton_sections_of_not_generic_mem (meromorphicSections X E) V h
    exact Subsingleton.elim _ _

/-- `stalkMapSection` is linear. -/
theorem stalkMapSection_smul (V : X.Opens) (r : Γ(X, V)) (x : Γ(F, V)) :
    stalkMapSection F E φ V (r • x) = r • stalkMapSection F E φ V x := by
  by_cases h : genericPoint X ∈ V
  · rw [stalkMapSection_of_mem _ _ _ _ h, stalkMapSection_of_mem _ _ _ _ h]
    refine Eq.trans (congrArg (genericStalkSection E V) ?_) (genericStalkSection_smul E V h r _)
    rw [← map_smul]
    exact congrArg φ (PresheafOfModules.germ_smul (R := X.presheaf) F.val _ _ h r x)
  · have := subsingleton_sections_of_not_generic_mem (meromorphicSections X E) V h
    exact Subsingleton.elim _ _

/-- `stalkMapSection` is compatible with restriction. -/
theorem stalkMapSection_map {U V : X.Opens} (i : V ⟶ U) (x : Γ(F, U)) :
    stalkMapSection F E φ V (F.presheaf.map i.op x) =
      (meromorphicSections X E).presheaf.map i.op (stalkMapSection F E φ U x) := by
  by_cases h : genericPoint X ∈ V
  · rw [stalkMapSection_of_mem _ _ _ _ h, stalkMapSection_of_mem _ _ _ _ (i.le h),
      F.presheaf.germ_res_apply]
    exact (map_genericStalkSection E i _).symm
  · have := subsingleton_sections_of_not_generic_mem (meromorphicSections X E) V h
    exact Subsingleton.elim _ _

/-- **The morphism `F ⟶ 𝒦_X(E)` given by a linear map `φ : F_ξ ⟶ E_ξ` of stalks at the generic
point**: a section `x` of `F` is sent to the section of `𝒦_X(E)` given by `φ(x_ξ)`. -/
def homOfStalkMap : F ⟶ meromorphicSections X E where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (AddMonoidHom.mk' (stalkMapSection F E φ V.unop)
        (stalkMapSection_add F E φ V.unop))
      naturality V V' i := by
        ext x
        exact stalkMapSection_map F E φ i.unop x }
    fun V r x ↦ stalkMapSection_smul F E φ V.unop r x

/-- The value of `homOfStalkMap` on a section over an open set containing the generic point. -/
theorem homOfStalkMap_app (V : X.Opens) (hV : genericPoint X ∈ V) (x : Γ(F, V)) :
    Scheme.Modules.Hom.app (homOfStalkMap F E φ) V x =
      genericStalkSection E V (φ (F.presheaf.germ V _ hV x)) := stalkMapSection_of_mem F E φ V hV x
end

/-! ### Monomorphisms -/

section

variable {F E : X.Modules}

/-- A morphism of modules on an integral scheme that is injective on the sections over every open
set containing the generic point is a monomorphism. -/
theorem mono_of_injective_app {M N : X.Modules} (g : M ⟶ N)
    (h : ∀ V : X.Opens, genericPoint X ∈ V → Function.Injective (Scheme.Modules.Hom.app g V)) :
    Mono g :=
  SheafOfModules.mono_of_forall_app_injective g fun V ↦ by
    by_cases hV : genericPoint X ∈ V.unop
    · exact h V.unop hV
    · have : Subsingleton (M.val.obj V) := subsingleton_sections_of_not_generic_mem M V.unop hV
      exact Function.injective_of_subsingleton _

/-- **An injective map `F_ξ ⟶ E_ξ` embeds a torsion-free quasi-coherent module `F` in `𝒦_X(E)`**,
for `E` quasi-coherent. -/
theorem mono_homOfStalkMap [F.IsQuasicoherent] [E.IsQuasicoherent] (hF : IsTorsionFree F)
    (φ : F.presheaf.stalk (genericPoint X) →ₗ[X.presheaf.stalk (genericPoint X)]
      E.presheaf.stalk (genericPoint X)) (hφ : Function.Injective φ) : Mono (homOfStalkMap F E φ) :=
  mono_of_injective_app _ fun V hV a b hab ↦ by
    rw [homOfStalkMap_app _ _ _ _ hV, homOfStalkMap_app _ _ _ _ hV] at hab
    exact injective_generic_germ_of_isTorsionFree F hF hV
      (hφ (genericStalkSection_injective E V hV hab))

/-- **A torsion-free quasi-coherent module `E` embeds in `𝒦_X(E)`.** -/
theorem mono_toMeromorphicSections [E.IsQuasicoherent] (hE : IsTorsionFree E) :
    Mono (show E ⟶ meromorphicSections X E from toMeromorphicSectionSheafAsModule X E) :=
  mono_of_injective_app _ fun V hV a b hab ↦ by
    have hab := (toMeromorphicSections_app E V hV a).symm.trans
      (hab.trans (toMeromorphicSections_app E V hV b))
    exact injective_generic_germ_of_isTorsionFree E hE hV (genericStalkSection_injective E V hV hab)

end

end AlgebraicGeometry
