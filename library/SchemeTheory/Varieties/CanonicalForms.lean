/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Schemes.Modules.GenericSheaf
public import SchemeTheory.Varieties.CanonicalForms.Defs
public import SchemeTheory.Varieties.FormBasis
public import SchemeTheory.Varieties.FormGerm
import SchemeTheory.PropertiesOfSchemes.FunctionField.SectionsIntersectionStalks
import SchemeTheory.PropertiesOfSchemes.NormalCodimensionOne

/-!
# Canonical forms on a normal variety

Let `Z` be an integral scheme over a field `k`, with function field `k(Z)`, and `d` a natural
number. The canonical forms are the subsheaf of the constant sheaf `Ω^d_{k(Z)/k}` whose sections
over a nonempty open subset `U` are the elements that come from `Ω^d_{𝒪_{Z,z}/k}` for every point
`z` of codimension one of `U`.

## Main results

* `AlgebraicGeometry.Scheme.exists_genericSection_mem_canonicalForms_iff`: on a normal scheme over
  a perfect field, the stalk of the canonical forms at a regular point `z` is `Ω^d_{𝒪_{Z,z}/k}`.
* `AlgebraicGeometry.Scheme.genericSection_mem_canonicalForms_iff_exists_formGerm_eq`: over the
  regular locus, the canonical forms are the germs of differential forms.

## References

* [Stacks Project, Tag 031T](https://stacks.math.columbia.edu/tag/031T)
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential
open DCAG.Divisors

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] (d : ℕ)

/-- The germ at the generic point of a differential form over `U` is a canonical form over `U`. -/
theorem genericSection_formGerm_mem_canonicalForms (U : Z.Opens) [Nonempty U]
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    genericSection Z _ U (formGerm k f d U s) ∈ (canonicalForms k f d).obj (op U) := by
  rw [canonicalForms, genericSection_mem_stalkwiseSubmodule_iff]
  exact fun z _ hz ↦ (mem_integralForms_stalk_iff_exists_formGerm_eq k f d z _).mpr ⟨U, hz, s, rfl⟩

/-- If the germ of `t` at the generic point is a basis, then every differential form of the function
field is a unique multiple of the germ of `t`. -/
private theorem bijective_smul_formGerm (U : Z.Opens) [Nonempty U]
    (t : Γ(f.relativeDifferentialForms (d : ℤ), U)) (hη : genericPoint Z ∈ U)
    (ht : IsStalkBasis (f.relativeDifferentialForms (d : ℤ)) (genericPoint Z)
      ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U _ hη t)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    Function.Bijective fun c : Z.functionField ↦ c • formGerm k f d U t := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  refine ⟨fun c c' h ↦ ht.injective ((formStalkEquiv k f d (genericPoint Z)).injective
    ((formStalkEquiv_smul k f d _ c _).trans
      (h.trans (formStalkEquiv_smul k f d _ c' _).symm))), fun β ↦ ?_⟩
  obtain ⟨c, hc⟩ := ht.surjective ((formStalkEquiv k f d (genericPoint Z)).symm β)
  exact ⟨c, (formStalkEquiv_smul k f d _ c _).symm.trans
    ((congrArg _ hc).trans (AddEquiv.apply_symm_apply _ β))⟩

/-- Let `Z` be normal, and `t` a basis of the sheaf of differential forms `Ω^d_{Z/k}` over a
nonempty open subset `U`, with germ `β₀` at the generic point.  Then the canonical forms over `U`
are the products `c β₀` with `c` in `Γ(U, 𝒪_Z)`. -/
theorem genericSection_mem_canonicalForms_iff_of_isStalkBasis [IsNormal Z] [LocallyOfFiniteType f]
    (U : Z.Opens) [Nonempty U] (t : Γ(f.relativeDifferentialForms (d : ℤ), U))
    (ht : ∀ (y : Z) (hy : y ∈ U), IsStalkBasis (f.relativeDifferentialForms (d : ℤ)) y
      ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U y hy t)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) ↔
        ∃ c : Γ(Z, U), Z.germToFunctionField U c • formGerm k f d U t = β := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let (z : Z) : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
  have (z : Z) := isScalarTower_algebraStalkOfField k f z
  let F := f.relativeDifferentialForms (d : ℤ)
  let β₀ := formGerm k f d U t
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  have hη : genericPoint Z ∈ U :=
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hbij := bijective_smul_formGerm k f d U t hη (ht _ hη)
  intro β
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ : ∃ c : Z.functionField, c • β₀ = β := hbij.2 β
    rw [canonicalForms, genericSection_mem_stalkwiseSubmodule_iff] at h
    obtain ⟨a, ha⟩ := exists_germToFunctionField_eq_of_forall_mem_range Z U c fun z ↦
      mem_range_algebraMap_stalk_of_forall_coheight_eq_one z.1 fun y hy hyz ↦ by
        have hyU : y ∈ U := hyz.mem_open U.isOpen z.2
        obtain ⟨x, hx⟩ := h y hy hyU
        obtain ⟨r, hr⟩ := (ht y hyU).surjective ((formStalkEquiv k f d y).symm x)
        refine ⟨r, hbij.1 ?_⟩
        have hrx : r • formStalkEquiv k f d y (F.presheaf.germ U y hyU t) = x :=
          (formStalkEquiv_smul k f d y r _).symm.trans
            ((congrArg _ hr).trans (AddEquiv.apply_symm_apply _ x))
        change algebraMap _ Z.functionField r • β₀ = c • β₀
        rw [algebraMap_smul, ← hx, ← hrx, LinearMap.map_smul]
        exact congrArg (r • ·) (formGerm_eq_mapExteriorPower k f d U hyU t)
    exact ⟨a, congrArg (· • β₀) ha⟩
  · rintro ⟨c, rfl⟩
    rw [← formGerm_smul]
    exact genericSection_formGerm_mem_canonicalForms k f d U _

/-- Over an open subset consisting of regular points, a differential form of degree `d` is
determined by its germ at the generic point. -/
theorem injective_formGerm [PerfectField k] [LocallyOfFiniteType f] {d : ℕ}
    (hd : topologicalKrullDim Z = d) (U : Z.Opens) [Nonempty U]
    (hU : ∀ z ∈ U, IsRegularLocalRing (Z.presheaf.stalk z)) :
    Function.Injective (formGerm k f d U) := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let (z : Z) : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
  have (z : Z) := isScalarTower_algebraStalkOfField k f z
  let F := f.relativeDifferentialForms (d : ℤ)
  intro s t h
  refine TopCat.Presheaf.section_ext ⟨F.presheaf, F.isSheaf⟩ U s t fun z hz ↦ ?_
  have := hU z hz
  rw [formGerm_eq_mapExteriorPower k f d U hz, formGerm_eq_mapExteriorPower k f d U hz] at h
  exact (formStalkEquiv k f d z).injective
    ((free_exteriorPower_and_injective_of_isRegularLocalRing_stalk k f hd z).2.2.1 h)

/-- A regular point `z` of a normal scheme has a neighbourhood in every open subset `U` containing
it over which every canonical form over `U` is the germ of a differential form. -/
private theorem exists_forall_exists_formGerm_eq [PerfectField k] [IsNormal Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z)
    [IsRegularLocalRing (Z.presheaf.stalk z)] (U : Z.Opens) (hz : z ∈ U) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∃ (W : Z.Opens) (hzW : z ∈ W), W ≤ U ∧ ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) →
        ∃ s : Γ(f.relativeDifferentialForms (d : ℤ), W),
          haveI : Nonempty W := ⟨⟨z, hzW⟩⟩
          formGerm k f d W s = β := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let F := f.relativeDifferentialForms (d : ℤ)
  obtain ⟨V, hzV, t, ht⟩ := isTrivializedNear_relativeDifferentialForms k f hd z
  let W : Z.Opens := V ⊓ U
  let i : W ⟶ V := homOfLE inf_le_left
  let j : W ⟶ U := homOfLE inf_le_right
  have hzW : z ∈ W := ⟨hzV, hz⟩
  have : Nonempty W := ⟨⟨z, hzW⟩⟩
  refine ⟨W, hzW, inf_le_right, fun β hβ ↦ ?_⟩
  obtain ⟨c, hc⟩ := (genericSection_mem_canonicalForms_iff_of_isStalkBasis k f d W
    (F.presheaf.map i.op t) (fun y hy ↦ by
      rw [TopCat.Presheaf.germ_res_apply]
      exact ht y hy.1) β).mp ((canonicalForms k f d).map j.op hβ)
  exact ⟨c • F.presheaf.map i.op t, (formGerm_smul k f d W c _).trans hc⟩

/-- **Lemma 4.5 (1)** (`lem:canonical-sheaf1`), the stalks.

Source statement: "For every regular point $z$ of $Z$ (e.g. a point of codimension at most one), the
stalk of $\mathcal{M}$ at $z$ is $\Omega^d_{\mathcal{O}_{Z,z}/k}$."

Here `ℳ` is `canonicalForms`, the field `k` is perfect, and `Z` is a normal integral scheme locally
of finite type over `k`.  The stalk at `z` of a subsheaf of the constant sheaf `Ω^d_{k(Z)/k}`
consists of the elements that are sections of the subsheaf over some neighbourhood of `z`. -/
@[paper Lan26n "lem:canonical-sheaf" "(1), the stalks"]
theorem exists_genericSection_mem_canonicalForms_iff (k : Type u) [Field k] [PerfectField k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z] [LocallyOfFiniteType f]
    {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z) [IsRegularLocalRing (Z.presheaf.stalk z)] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI (z : Z) : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
    haveI (z : Z) := isScalarTower_algebraStalkOfField k f z
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∃ U : Z.Opens, z ∈ U ∧ genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U)) ↔
        β ∈ KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  intro β
  rw [mem_integralForms_stalk_iff_exists_formGerm_eq]
  constructor
  · rintro ⟨U, hz, h⟩
    obtain ⟨W, hzW, -, hW⟩ := exists_forall_exists_formGerm_eq k f hd z U hz
    exact ⟨W, hzW, hW β h⟩
  · rintro ⟨U, hz, s, rfl⟩
    have : Nonempty U := ⟨⟨z, hz⟩⟩
    exact ⟨U, hz, genericSection_formGerm_mem_canonicalForms k f d U s⟩

/-- **Lemma 4.5 (1)** (`lem:canonical-sheaf1`), the sections over the regular locus.

Source statement: "More precisely, on the regular locus of $Z$, $\mathcal{M}$ is the image of
$\Omega^d_{Z/k}$ under the map to the constant sheaf $\Omega^d_{k(Z)/k}$ which sends a section to
its germ at the generic point of $Z$."

Here the image is computed on sections: over every nonempty open subset `U` consisting of regular
points, the sections of `ℳ` are exactly the germs of the sections of `Ω^d_{Z/k}` over `U`.  The map
is injective over `U` (`injective_formGerm`), so its image is a sheaf. -/
@[paper Lan26n "lem:canonical-sheaf" "(1), the image"]
theorem genericSection_mem_canonicalForms_iff_exists_formGerm_eq (k : Type u) [Field k]
    [PerfectField k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (U : Z.Opens) [Nonempty U]
    (hU : ∀ z ∈ U, IsRegularLocalRing (Z.presheaf.stalk z)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) ↔
        ∃ s : Γ(f.relativeDifferentialForms (d : ℤ), U), formGerm k f d U s = β := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let F := f.relativeDifferentialForms (d : ℤ)
  intro β
  constructor
  · intro h
    have key (z : U) := by
      have := hU z z.2
      exact exists_forall_exists_formGerm_eq k f hd z.1 U z.2
    choose W hzW hWU hW using key
    have (z : U) : Nonempty (W z) := ⟨⟨z, hzW z⟩⟩
    choose s hs using fun z ↦ hW z β h
    have hcompat : TopCat.Presheaf.IsCompatible F.presheaf W s := fun x y ↦ by
      have : Nonempty (W x ⊓ W y : Z.Opens) := ⟨⟨genericPoint Z,
        ((genericPoint_spec Z).mem_open_set_iff (W x).isOpen).mpr ⟨x, trivial, hzW x⟩,
        ((genericPoint_spec Z).mem_open_set_iff (W y).isOpen).mpr ⟨y, trivial, hzW y⟩⟩⟩
      refine injective_formGerm k f hd (W x ⊓ W y) (fun z hz ↦ hU z (hWU x hz.1)) ?_
      exact ((formGerm_map k f d _ _).trans (hs x)).trans
        ((formGerm_map k f d _ _).trans (hs y)).symm
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨F.presheaf, F.isSheaf⟩ W U
      (fun z ↦ homOfLE (hWU z)) (fun z hz ↦ Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩) s hcompat
    let z : U := Classical.arbitrary U
    exact ⟨t, (formGerm_map k f d (homOfLE (hWU z)) t).symm.trans
      ((congrArg _ (ht z)).trans (hs z))⟩
  · rintro ⟨s, rfl⟩
    exact genericSection_formGerm_mem_canonicalForms k f d U s

/-- Over an open subset consisting of regular points, the sections of the sheaf of canonical forms
are the elements of `Ω^d_{k(Z)/k}` that are forms at every point. -/
theorem genericSection_mem_canonicalForms_iff (k : Type u) [Field k] [PerfectField k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z] [LocallyOfFiniteType f]
    {d : ℕ} (hd : topologicalKrullDim Z = d) (U : Z.Opens) [Nonempty U]
    (hU : ∀ z ∈ U, IsRegularLocalRing (Z.presheaf.stalk z)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI (z : Z) : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
    haveI (z : Z) := isScalarTower_algebraStalkOfField k f z
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) ↔
        ∀ z ∈ U,
          β ∈ KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  intro β
  refine ⟨fun h z hz ↦ ?_, fun h ↦ ?_⟩
  · have := hU z hz
    exact (exists_genericSection_mem_canonicalForms_iff k f hd z β).mp ⟨U, hz, h⟩
  · rw [canonicalForms, genericSection_mem_stalkwiseSubmodule_iff]
    exact fun z _ hz ↦ h z hz

end AlgebraicGeometry.Scheme
