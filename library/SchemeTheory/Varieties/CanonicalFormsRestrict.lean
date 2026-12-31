/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Varieties.CanonicalForms

/-!
# The canonical forms as a pushforward from the regular locus

Let `Z` be a normal integral scheme of dimension `d`, locally of finite type over a perfect field
`k`, and `V` an open subset of `Z` that consists of regular points and contains every point of
codimension one.  The canonical forms of `Z` are the pushforward of `Ω^d_{V/k}` from `V`.

## Main definitions

* `AlgebraicGeometry.Scheme.formGermHom`: the map from `Ω^d_{Z/k}` to the sheaf of canonical forms
  that sends a form to its germ at the generic point.

## Main results

* `AlgebraicGeometry.Scheme.isIso_restrictFunctor_map_formGermHom`: this map is an isomorphism over
  `V`.
* `AlgebraicGeometry.Scheme.isIso_restrictAdjunction_unit_canonicalForms`: the sheaf of canonical
  forms is the pushforward of its restriction to `V`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] (d : ℕ)

/-- A map of modules that is bijective on the sections over every open subset contained in the image
of an open immersion restricts to an isomorphism. -/
theorem Modules.isIso_restrictFunctor_map {X Y : Scheme.{u}} (h : X ⟶ Y) [IsOpenImmersion h]
    {M N : Y.Modules} (φ : M ⟶ N) (hφ : ∀ U ≤ h.opensRange, Function.Bijective (φ.app U)) :
    IsIso ((Modules.restrictFunctor h).map φ) :=
  Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr (hφ (h ''ᵁ U) (h.image_le_opensRange U))

/-- A module is the pushforward of its restriction to an open subset `V` if every section over
`V ∩ U` extends uniquely to `U`, for all `U`. -/
theorem Modules.isIso_restrictAdjunction_unit {X : Scheme.{u}} (V : X.Opens) (M : X.Modules)
    (h : ∀ (U W : X.Opens) (i : W ⟶ U), W = V ⊓ U → Function.Bijective (M.presheaf.map i.op)) :
    IsIso ((Modules.restrictAdjunction V.ι).unit.app M) :=
  Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
    (h U _ (homOfLE (V.ι.image_preimage_le U))
      ((V.ι.image_preimage_eq_opensRange_inf U).trans (congrArg (· ⊓ U) V.opensRange_ι)))

/-- A module has no nonzero section over the empty set. -/
private theorem Modules.subsingleton_section {X : Scheme.{u}} (M : X.Modules) {U : X.Opens}
    (hU : ¬ Nonempty U) : Subsingleton Γ(M, U) := by
  obtain rfl : U = ⊥ := by
    ext x
    exact ⟨fun h ↦ (hU ⟨x, h⟩).elim, fun h ↦ h.elim⟩
  exact Module.subsingleton Γ(X, ⊥) _

/-- The germ at the generic point is additive, as a section of the canonical forms. -/
theorem genericSubsheafSection_formGerm_add (U : Z.Opens) [Nonempty U]
    (s t : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    genericSubsheafSection _ (genericSection_formGerm_mem_canonicalForms k f d U (s + t)) =
      genericSubsheafSection _ (genericSection_formGerm_mem_canonicalForms k f d U s) +
        genericSubsheafSection _ (genericSection_formGerm_mem_canonicalForms k f d U t) := by
  refine injective_genericSubsheafι_app _ U ?_
  refine Eq.trans ?_ (((genericSubsheafι (canonicalForms k f d)).app U).hom.map_add
    (genericSubsheafSection _ (genericSection_formGerm_mem_canonicalForms k f d U s))
    (genericSubsheafSection _ (genericSection_formGerm_mem_canonicalForms k f d U t))).symm
  exact (congrArg (genericSection Z _ U) (map_add (formGerm k f d U) s t)).trans (map_add _ _ _)

open Classical in
/-- The germ at the generic point of the differential forms over an open subset, as a map to the
canonical forms; it is zero over the empty set. -/
noncomputable def formGermSection (U : Z.Opens) :
    Γ(f.relativeDifferentialForms (d : ℤ), U) →+ Γ(genericSubsheaf (canonicalForms k f d), U) :=
  if _ : Nonempty U then
    AddMonoidHom.mk' (fun s ↦
      genericSubsheafSection _ (genericSection_formGerm_mem_canonicalForms k f d U s))
        (genericSubsheafSection_formGerm_add k f d U)
  else 0

theorem formGermSection_apply (U : Z.Opens) [h : Nonempty U]
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    formGermSection k f d U s =
      genericSubsheafSection _ (genericSection_formGerm_mem_canonicalForms k f d U s) := by
  rw [formGermSection, dite_eq_left h, AddMonoidHom.mk'_apply]

/-- The germ map commutes with restriction to a smaller open subset. -/
theorem formGermSection_map {U W : Z.Opens} (i : W ⟶ U)
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    formGermSection k f d W ((f.relativeDifferentialForms (d : ℤ)).presheaf.map i.op s) =
      (genericSubsheaf (canonicalForms k f d)).presheaf.map i.op (formGermSection k f d U s) := by
  by_cases hW : Nonempty W
  · have hU : Nonempty U := hW.map fun x ↦ ⟨x.1, i.le x.2⟩
    rw [formGermSection_apply, formGermSection_apply]
    exact injective_genericSubsheafι_app _ W
      (congrArg (genericSection Z _ W) (formGerm_map k f d i s))
  · have := Modules.subsingleton_section (genericSubsheaf (canonicalForms k f d)) hW
    exact Subsingleton.elim _ _

/-- The germ map is linear. -/
theorem formGermSection_smul (U : Z.Opens) (r : Γ(Z, U))
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    formGermSection k f d U (r • s) = r • formGermSection k f d U s := by
  by_cases hU : Nonempty U
  · rw [formGermSection_apply, formGermSection_apply]
    exact injective_genericSubsheafι_app _ U
      ((congrArg (genericSection Z _ U) (formGerm_smul k f d U r s)).trans
        (smul_genericSection Z _ U r _).symm)
  · have := Modules.subsingleton_section (genericSubsheaf (canonicalForms k f d)) hU
    exact Subsingleton.elim _ _

/-- The map from `Ω^d_{Z/k}` to the sheaf of canonical forms that sends a form to its germ at the
generic point. -/
noncomputable def formGermHom :
    f.relativeDifferentialForms (d : ℤ) ⟶ genericSubsheaf (canonicalForms k f d) where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (formGermSection k f d U.unop)
      naturality _ _ i := by
        ext s
        exact formGermSection_map k f d i.unop s }
    fun U r s ↦ formGermSection_smul k f d U.unop r s

/-- The map to the canonical forms sends a differential form to its germ at the generic point. -/
theorem formGermHom_app (U : Z.Opens) [Nonempty U]
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    (formGermHom k f d).app U s =
      genericSubsheafSection _ (genericSection_formGerm_mem_canonicalForms k f d U s) :=
  formGermSection_apply k f d U s

/-- Over an open subset consisting of regular points, the map from `Ω^d_{Z/k}` to the sheaf of
canonical forms is bijective on sections. -/
theorem bijective_formGermHom_app [PerfectField k] [IsNormal Z] [LocallyOfFiniteType f] {d : ℕ}
    (hd : topologicalKrullDim Z = d) (U : Z.Opens)
    (hU : ∀ z ∈ U, IsRegularLocalRing (Z.presheaf.stalk z)) :
    Function.Bijective ((formGermHom k f d).app U) := by
  by_cases h : Nonempty U
  · refine ⟨fun s t hst ↦ injective_formGerm k f hd U hU ?_, fun s ↦ ?_⟩
    · rw [formGermHom_app, formGermHom_app] at hst
      exact (bijective_genericSection Z _ U).1
        (congrArg ((genericSubsheafι (canonicalForms k f d)).app U) hst)
    · obtain ⟨β, hβ, rfl⟩ := exists_genericSubsheafSection_eq _ s
      obtain ⟨t, rfl⟩ :=
        (genericSection_mem_canonicalForms_iff_exists_formGerm_eq k f hd U hU β).mp hβ
      exact ⟨t, formGermHom_app k f d U t⟩
  · have := Modules.subsingleton_section (f.relativeDifferentialForms (d : ℤ)) h
    have := Modules.subsingleton_section (genericSubsheaf (canonicalForms k f d)) h
    exact ⟨Function.injective_of_subsingleton _, fun s ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Over an open subset `V` consisting of regular points, the map from `Ω^d_{Z/k}` to the sheaf of
canonical forms is an isomorphism. -/
theorem isIso_restrictFunctor_map_formGermHom [PerfectField k] [IsNormal Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (V : Z.Opens)
    (hV : ∀ z ∈ V, IsRegularLocalRing (Z.presheaf.stalk z)) :
    IsIso ((Modules.restrictFunctor V.ι).map (formGermHom k f d)) :=
  Modules.isIso_restrictFunctor_map V.ι _ fun U hU ↦
    bijective_formGermHom_app k f hd U fun z hz ↦ hV z (V.opensRange_ι.le (hU hz))

/-- If `V` contains every point of codimension one, then the sheaf of canonical forms is the
pushforward of its restriction to `V`. -/
theorem isIso_restrictAdjunction_unit_canonicalForms (V : Z.Opens)
    [Nonempty V] (hV : ∀ z : Z, Order.coheight z = 1 → z ∈ V) :
    IsIso ((Modules.restrictAdjunction V.ι).unit.app (genericSubsheaf (canonicalForms k f d))) := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  refine Modules.isIso_restrictAdjunction_unit V _ fun U W i hW ↦ ?_
  by_cases hU : Nonempty U
  swap
  · have := Modules.subsingleton_section (genericSubsheaf (canonicalForms k f d)) hU
    have := Modules.subsingleton_section (genericSubsheaf (canonicalForms k f d))
      fun h ↦ hU (h.map fun x : W ↦ ⟨x.1, i.le x.2⟩)
    exact ⟨Function.injective_of_subsingleton _, fun s ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have : Nonempty W := by
    have h {A : Z.Opens} (hA : Nonempty A) : genericPoint Z ∈ A :=
      ((genericPoint_spec Z).mem_open_set_iff A.isOpen).mpr (by simpa using hA)
    exact ⟨⟨genericPoint Z, hW ▸ ⟨h ‹_›, h hU⟩⟩⟩
  constructor
  · intro s t hst
    obtain ⟨β, hβ, rfl⟩ := exists_genericSubsheafSection_eq _ s
    obtain ⟨γ, hγ, rfl⟩ := exists_genericSubsheafSection_eq _ t
    have h : genericSection Z _ W β = genericSection Z _ W γ :=
      congrArg ((genericSubsheafι (canonicalForms k f d)).app W) hst
    obtain rfl := (bijective_genericSection Z _ W).1 h
    rfl
  · intro s
    obtain ⟨β, hβ, rfl⟩ := exists_genericSubsheafSection_eq _ s
    have h : genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) := by
      rw [canonicalForms, genericSection_mem_stalkwiseSubmodule_iff] at hβ ⊢
      exact fun z hz hzU ↦ hβ z hz (hW ▸ ⟨hV z hz, hzU⟩)
    exact ⟨genericSubsheafSection _ h, injective_genericSubsheafι_app _ W rfl⟩

end AlgebraicGeometry.Scheme
