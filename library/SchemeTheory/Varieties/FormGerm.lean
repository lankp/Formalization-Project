/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.DeRham.Gysin.FormRestrictionStalk
public import SchemeTheory.Varieties.FormGerm.Defs
public import SchemeTheory.Varieties.FormGerm.Stalk
public import SchemeTheory.Varieties.FormGerm.Wedge.Defs
public import SchemeTheory.Varieties.RegularForms

/-!
# Germs of differential forms at the generic point
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential
open DCAG.RelativeDifferentialStalkMap

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (d : ℕ)

theorem formStalkEquiv_smul (z : Z) (r : Z.presheaf.stalk z)
    (s : (f.relativeDifferentialForms (d : ℤ)).presheaf.stalk z) :
    letI := algebraStalkOfField k f z
    formStalkEquiv k f d z (r • s) = r • formStalkEquiv k f d z s :=
  (exists_formStalkEquiv k f d z).choose_spec.1 r s

theorem formStalkEquiv_germ_smul (z : Z) (U : Z.Opens) (hz : z ∈ U) (r : Γ(Z, U))
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    letI := algebraStalkOfField k f z
    formStalkEquiv k f d z ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U z hz (r • s)) =
      Z.presheaf.germ U z hz r •
        formStalkEquiv k f d z ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U z hz s) :=
  (congrArg _ (PresheafOfModules.germ_smul (R := Z.presheaf)
    (f.relativeDifferentialForms (d : ℤ)).val z U hz r s)).trans (formStalkEquiv_smul k f d z _ _)

theorem formStalkEquiv_germ_formWedge (z : Z) (U : Z.Opens) (hz : z ∈ U) (b : Fin d → Γ(Z, U)) :
    letI := algebraStalkOfField k f z
    formStalkEquiv k f d z
        ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U z hz (formWedge k f d U b)) =
      exteriorPower.ιMulti _ d fun j ↦ KaehlerDifferential.D k _ (Z.presheaf.germ U z hz (b j)) :=
  (exists_formStalkEquiv k f d z).choose_spec.2 U hz b

variable [IsIntegral Z]

theorem formGerm_map {U W : Z.Opens} [Nonempty U] [Nonempty W] (i : W ⟶ U)
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    formGerm k f d W ((f.relativeDifferentialForms (d : ℤ)).presheaf.map i.op s) =
      formGerm k f d U s :=
  congrArg (formStalkEquiv k f d (genericPoint Z))
    (TopCat.Presheaf.germ_res_apply (f.relativeDifferentialForms (d : ℤ)).presheaf i _ _ s)

theorem formGerm_smul (U : Z.Opens) [Nonempty U] (r : Γ(Z, U))
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    formGerm k f d U (r • s) = Z.germToFunctionField U r • formGerm k f d U s :=
  formStalkEquiv_germ_smul k f d (genericPoint Z) U _ r s

theorem formGerm_formWedge (U : Z.Opens) [Nonempty U] (b : Fin d → Γ(Z, U)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    formGerm k f d U (formWedge k f d U b) =
      exteriorPower.ιMulti _ d fun j ↦
        KaehlerDifferential.D k _ (Z.germToFunctionField U (b j)) :=
  formStalkEquiv_germ_formWedge k f d (genericPoint Z) U _ b

/-- The element `x` of `Ω^d_{𝒪_{Z,z}/k}` is the germ at `z` of a differential form on a
neighbourhood of `z`, whose germ at the generic point is the image of `x`. -/
private def IsFormGerm (z : Z) :
    letI := algebraStalkOfField k f z
    ⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k] → Prop :=
  letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  letI := algebraStalkOfField k f z
  haveI := isScalarTower_algebraStalkOfField k f z
  fun x ↦ ∃ (U : Z.Opens) (hz : z ∈ U) (s : Γ(f.relativeDifferentialForms (d : ℤ), U)),
    haveI : Nonempty U := ⟨⟨z, hz⟩⟩
    formStalkEquiv k f d z ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U z hz s) = x ∧
      formGerm k f d U s =
        KaehlerDifferential.mapExteriorPower k (Z.presheaf.stalk z) Z.functionField d x

variable {k f d} in
private theorem IsFormGerm.smul {z : Z} (r : Z.presheaf.stalk z) :
    letI := algebraStalkOfField k f z
    ∀ {x : ⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]}, IsFormGerm k f d z x →
      IsFormGerm k f d z (r • x) := by
  let F := f.relativeDifferentialForms (d : ℤ)
  rintro x ⟨U, hU, s, hs, hs'⟩
  obtain ⟨V, hV, a, rfl⟩ := Z.presheaf.exists_germ_eq r
  have : Nonempty U := ⟨⟨z, hU⟩⟩
  have : Nonempty V := ⟨⟨z, hV⟩⟩
  let W : Z.Opens := U ⊓ V
  have hW : z ∈ W := ⟨hU, hV⟩
  have : Nonempty W := ⟨⟨z, hW⟩⟩
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  refine ⟨W, hW, Z.presheaf.map j.op a • F.presheaf.map i.op s, ?_, ?_⟩
  · refine (formStalkEquiv_germ_smul k f d z W hW _ _).trans ?_
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hs]
  · refine (formGerm_smul k f d W _ _).trans ?_
    rw [formGerm_map, hs', map_smul, ← Z.algebraMap_germ_eq_germToFunctionField hW,
      TopCat.Presheaf.germ_res_apply, algebraMap_smul]

variable {k f d} in
private theorem IsFormGerm.add {z : Z} :
    letI := algebraStalkOfField k f z
    ∀ {x y : ⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]}, IsFormGerm k f d z x →
      IsFormGerm k f d z y → IsFormGerm k f d z (x + y) := by
  let F := f.relativeDifferentialForms (d : ℤ)
  rintro x y ⟨U, hU, s, hs, hs'⟩ ⟨V, hV, t, ht, ht'⟩
  have : Nonempty U := ⟨⟨z, hU⟩⟩
  have : Nonempty V := ⟨⟨z, hV⟩⟩
  let W : Z.Opens := U ⊓ V
  have hW : z ∈ W := ⟨hU, hV⟩
  have : Nonempty W := ⟨⟨z, hW⟩⟩
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  refine ⟨W, hW, F.presheaf.map i.op s + F.presheaf.map j.op t, ?_, ?_⟩
  · rw [← hs, ← ht, ← map_add, map_add, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply]
  · rw [map_add, formGerm_map, formGerm_map, hs', ht', map_add]

/-- Every element of `Ω^d_{𝒪_{Z,z}/k}` is the germ at `z` of a differential form on a neighbourhood
of `z`, whose germ at the generic point is the image of the element. -/
private theorem isFormGerm (z : Z) :
    letI := algebraStalkOfField k f z
    ∀ x : ⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k], IsFormGerm k f d z x := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let := algebraStalkOfField k f z
  have := isScalarTower_algebraStalkOfField k f z
  intro x
  have hx : x ∈ Submodule.span k _ := (Crystalline.span_range_smul_ιMulti_eq_top
    (R := k) (KaehlerDifferential.D k (Z.presheaf.stalk z))
    (KaehlerDifferential.span_range_derivation k _) d).symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine IsFormGerm.smul _ ?_
    obtain ⟨U, hU, a, ha⟩ := exists_germ_eq_of_fin z fun j ↦ b j.succ
    have : Nonempty U := ⟨⟨z, hU⟩⟩
    refine ⟨U, hU, formWedge k f d U a, ?_, ?_⟩
    · rw [formStalkEquiv_germ_formWedge]
      congr 1
      funext j
      exact congrArg _ (ha j)
    · rw [formGerm_formWedge, KaehlerDifferential.mapExteriorPower_ιMulti]
      congr 1
      funext j
      rw [KaehlerDifferential.map_D, ← ha j]
      exact congrArg _ (Z.algebraMap_germ_eq_germToFunctionField hU (a j)).symm
  | zero => exact ⟨⊤, trivial, 0, by simp⟩
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact algebraMap_smul (Z.presheaf.stalk z) c x ▸ hx.smul _

/-- The germ of a differential form at the generic point is the image of its germ at any point `z`
under `Ω^d_{𝒪_{Z,z}/k} → Ω^d_{k(Z)/k}`. -/
theorem formGerm_eq_mapExteriorPower (U : Z.Opens) [Nonempty U] {z : Z} (hz : z ∈ U)
    (s : Γ(f.relativeDifferentialForms (d : ℤ), U)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI := algebraStalkOfField k f z
    haveI := isScalarTower_algebraStalkOfField k f z
    formGerm k f d U s =
      KaehlerDifferential.mapExteriorPower k (Z.presheaf.stalk z) Z.functionField d
        (formStalkEquiv k f d z
          ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U z hz s)) := by
  obtain ⟨V, hV, t, ht, ht'⟩ := isFormGerm k f d z (formStalkEquiv k f d z
    ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U z hz s))
  have : Nonempty V := ⟨⟨z, hV⟩⟩
  obtain ⟨W, hW, i, j, h⟩ := TopCat.Presheaf.germ_eq _ z hV hz t s
    ((formStalkEquiv k f d z).injective ht)
  have : Nonempty W := ⟨⟨z, hW⟩⟩
  rw [← ht', ← formGerm_map k f d j s, ← h, formGerm_map]

/-- The forms at a point `z` are the germs at the generic point of the differential forms on
neighbourhoods of `z`. -/
theorem mem_integralForms_stalk_iff_exists_formGerm_eq (z : Z) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI := algebraStalkOfField k f z
    haveI := isScalarTower_algebraStalkOfField k f z
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      β ∈ KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d ↔
        ∃ (U : Z.Opens) (hz : z ∈ U) (s : Γ(f.relativeDifferentialForms (d : ℤ), U)),
          haveI : Nonempty U := ⟨⟨z, hz⟩⟩
          formGerm k f d U s = β := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let := algebraStalkOfField k f z
  have := isScalarTower_algebraStalkOfField k f z
  intro β
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨U, hz, s, -, hs⟩ := isFormGerm k f d z x
    exact ⟨U, hz, s, hs⟩
  · rintro ⟨U, hz, s, rfl⟩
    have : Nonempty U := ⟨⟨z, hz⟩⟩
    exact ⟨_, (formGerm_eq_mapExteriorPower k f d U hz s).symm⟩

end AlgebraicGeometry.Scheme
