/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/RestrictGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.HomGlue

/-!
# Glueing a morphism of sheaves of modules from morphisms of the restrictions

Morphisms between the restrictions of two sheaves of modules to the members of an open covering glue
if they act in the same way on the sections over every open contained in two members.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.restrictHomSection`: the action of a morphism of restrictions
  to `W` on the sections over an open `U ≤ W`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_restrictFunctor_map_eq_of_cover`: the glueing.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-- Restricting twice along inclusions of opens is restricting once, for the structure sheaf. -/
theorem scheme_presheaf_map_homOfLE_comp {X : Scheme.{u}} {U V Z : X.Opens} (h₁ : V ≤ U)
    (h₂ : Z ≤ V) (r : Γ(X, U)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op r) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op r := by
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  congr 2

/-- Restricting a section of the structure sheaf from an open to itself gives it back. -/
theorem scheme_presheaf_map_homOfLE_self {X : Scheme.{u}} {U : X.Opens} (h : U ≤ U)
    (r : Γ(X, U)) : X.presheaf.map (homOfLE h).op r = r := by
  simp

section

variable {X : Scheme.{u}} {M N : X.Modules}

/-- The action, on the sections over an open `U` contained in `W`, of a morphism between the
restrictions of `M` and `N` to `W`. -/
noncomputable def restrictHomSection {W : X.Opens}
    (χ : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    {U : X.Opens} (h : U ≤ W) (m : Γ(M, U)) : Γ(N, U) :=
  N.presheaf.map (homOfLE (Scheme.Opens.image_preimage_ι h).ge).op
    ((N.restrictAppIso W.ι (W.ι ⁻¹ᵁ U)).hom
      (χ.app (W.ι ⁻¹ᵁ U) ((M.restrictAppIso W.ι (W.ι ⁻¹ᵁ U)).inv
        (M.presheaf.map (homOfLE (Scheme.Opens.image_preimage_ι h).le).op m))))

/-- The restriction to `W` of a morphism `φ : M ⟶ N` acts on the sections over an open `V` of `W` as
`φ` acts on the sections over `W.ι ''ᵁ V`. -/
theorem restrictFunctor_map_app_apply (φ : M ⟶ N) {W : X.Opens} (V : W.toScheme.Opens)
    (x : Γ(M, W.ι ''ᵁ V)) :
    (N.restrictAppIso W.ι V).hom
        (((Scheme.Modules.restrictFunctor W.ι).map φ).app V
          ((M.restrictAppIso W.ι V).inv x)) = φ.app (W.ι ''ᵁ V) x :=
  rfl

/-- The action on sections of a morphism between the restrictions of `M` and `N` to `W` is
additive. -/
theorem restrictHomSection_add {W : X.Opens}
    (χ : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    {U : X.Opens} (h : U ≤ W) (m m' : Γ(M, U)) :
    restrictHomSection χ h (m + m') = restrictHomSection χ h m + restrictHomSection χ h m' := by
  simp only [restrictHomSection, map_add]

/-- The action on the sections over `U` of a morphism between the restrictions of `M` and `N` to `W`
is homogeneous for the sections of the structure sheaf over `U`. -/
theorem restrictHomSection_smul {W : X.Opens}
    (χ : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    {U : X.Opens} (h : U ≤ W) (r : Γ(X, U)) (m : Γ(M, U)) :
    restrictHomSection χ h (r • m) = r • restrictHomSection χ h m := by
  simp only [restrictHomSection, Scheme.Modules.map_smul,
    Scheme.Modules.smul_restrictAppIso_inv_apply, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.smul_restrictAppIso_hom_apply, Iso.hom_inv_id_apply,
    scheme_presheaf_map_homOfLE_comp, scheme_presheaf_map_homOfLE_self]

/-- `restrictHomSection` followed by restriction to an open of `W` is the action of the morphism
over that open. -/
theorem presheaf_map_restrictHomSection {W : X.Opens}
    (χ : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    {U : X.Opens} (h : U ≤ W) (V : W.toScheme.Opens) (hV : W.ι ''ᵁ V ≤ U) (m : Γ(M, U)) :
    N.presheaf.map (homOfLE hV).op (restrictHomSection χ h m) =
      (N.restrictAppIso W.ι V).hom
        (χ.app V ((M.restrictAppIso W.ι V).inv (M.presheaf.map (homOfLE hV).op m))) := by
  have hk : V ≤ W.ι ⁻¹ᵁ U := (W.ι.preimage_image_eq V).ge.trans (W.ι.preimage_mono hV)
  rw [restrictHomSection, presheaf_map_homOfLE_comp,
    ← Scheme.Modules.map_restrictAppIso_hom_apply W.ι N (homOfLE hk).op,
    Hom_app_presheaf_map χ hk,
    Scheme.Modules.restrictAppIso_inv_map_apply W.ι M (homOfLE hk).op,
    presheaf_map_homOfLE_comp]

/-- Over the image of an open `V` of `W`, the action on sections of a morphism between the
restrictions of `M` and `N` to `W` is the action of that morphism over `V`. -/
theorem restrictHomSection_image {W : X.Opens}
    (χ : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    (V : W.toScheme.Opens) (h : W.ι ''ᵁ V ≤ W) (m : Γ(M, W.ι ''ᵁ V)) :
    restrictHomSection χ h m =
      (N.restrictAppIso W.ι V).hom (χ.app V ((M.restrictAppIso W.ι V).inv m)) := by
  simpa using presheaf_map_restrictHomSection χ h V le_rfl m

/-- The action on sections of a morphism between the restrictions of `M` and `N` to `W` commutes
with restriction along an inclusion of opens inside `W`. -/
theorem restrictHomSection_res {W : X.Opens}
    (χ : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    {U V : X.Opens} (hUV : U ≤ V) (hV : V ≤ W) (m : Γ(M, V)) :
    restrictHomSection χ (hUV.trans hV) (M.presheaf.map (homOfLE hUV).op m) =
      N.presheaf.map (homOfLE hUV).op (restrictHomSection χ hV m) := by
  have hsub : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) ≤ V := (Scheme.Opens.image_preimage_ι (hUV.trans hV)).le.trans hUV
  rw [restrictHomSection, presheaf_map_homOfLE_comp,
    ← presheaf_map_restrictHomSection χ hV (W.ι ⁻¹ᵁ U) hsub m, presheaf_map_homOfLE_comp]

/-- The action on sections of the restriction of a morphism `φ : M ⟶ N` to `W` is the action on
sections of `φ`. -/
theorem restrictHomSection_restrictFunctor_map (φ : M ⟶ N) {W U : X.Opens} (h : U ≤ W)
    (m : Γ(M, U)) :
    restrictHomSection ((Scheme.Modules.restrictFunctor W.ι).map φ) h m = φ.app U m := by
  rw [restrictHomSection, restrictFunctor_map_app_apply, ← Hom_app_presheaf_map,
    presheaf_map_homOfLE_comp]
  simp

/-- Two morphisms between the restrictions of `M` and `N` to `W` are equal if they act in the same
way on the sections over every open contained in `W`. -/
theorem restrictFunctor_map_eq_of_restrictHomSection {W : X.Opens}
    {χ₁ χ₂ : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι}
    (h : ∀ (U : X.Opens) (hU : U ≤ W) (m : Γ(M, U)),
      restrictHomSection χ₁ hU m = restrictHomSection χ₂ hU m) :
    χ₁ = χ₂ := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext x
  have key := (restrictHomSection_image χ₁ V (Scheme.Opens.ι_image_le _ V)
      ((M.restrictAppIso W.ι V).hom x)).symm.trans
    ((h _ (Scheme.Opens.ι_image_le _ V) _).trans
      (restrictHomSection_image χ₂ V (Scheme.Opens.ι_image_le _ V) _))
  simp only [Iso.hom_inv_id_apply] at key
  simpa using congrArg (fun z ↦ (N.restrictAppIso W.ι V).inv z) key

/-- Morphisms between the restrictions of `M` and `N` to the members of an open covering, any two of
which act in the same way on the sections over an open contained in both, are the restrictions of a
morphism `M ⟶ N`. -/
theorem exists_restrictFunctor_map_eq_of_cover {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : X, ∃ a, x ∈ W a)
    (χ : ∀ a, Scheme.Modules.restrict M (W a).ι ⟶ Scheme.Modules.restrict N (W a).ι)
    (hagree : ∀ (a b : ι) (U : X.Opens) (ha : U ≤ W a) (hb : U ≤ W b) (m : Γ(M, U)),
      restrictHomSection (χ a) ha m = restrictHomSection (χ b) hb m) :
    ∃ φ : M ⟶ N, ∀ a, (Scheme.Modules.restrictFunctor (W a).ι).map φ = χ a := by
  obtain ⟨φ, hφ⟩ := exists_hom_app_eq_of_cover W hW (fun a _ h ↦ restrictHomSection (χ a) h)
    (fun a _ h ↦ restrictHomSection_add (χ a) h) (fun a _ h ↦ restrictHomSection_smul (χ a) h)
    (fun a _ _ hUV hV ↦ restrictHomSection_res (χ a) hUV hV) hagree
  refine ⟨φ, fun a ↦ restrictFunctor_map_eq_of_restrictHomSection fun U hU m ↦ ?_⟩
  rw [restrictHomSection_restrictFunctor_map, hφ a U hU m]

end

end DCAG.AlgebraicGeometry.ModuleLimits
