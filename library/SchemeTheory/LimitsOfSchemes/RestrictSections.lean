/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/RestrictSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.HomGlue

/-!
# Morphisms between the restrictions to an open, and their action on sections

A morphism `θ : M|_O ⟶ N|_O` between the restrictions of two sheaves of modules to an open `O` acts
on the sections over the opens contained in `O`, compatibly with restriction.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.restrictHomApp`: the action on the sections over the image of
  an open of `O`.
* `DCAG.AlgebraicGeometry.ModuleLimits.restrictSections`: the action on the sections over an open
  contained in `O`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

section

variable {Y : TopCat.{u}} {C : Type*} [Category C]

/-- Restricting along two mutually inverse inclusions of opens is the identity. -/
theorem presheaf_map_homOfLE_comp_self (P : TopCat.Presheaf C Y) {U V : Opens Y}
    (h₁ : V ≤ U) (h₂ : U ≤ V) :
    P.map (homOfLE h₁).op ≫ P.map (homOfLE h₂).op = 𝟙 (P.obj (op U)) := by
  rw [← P.map_comp,
    show ((homOfLE h₁).op ≫ (homOfLE h₂).op) = 𝟙 (op U) from Subsingleton.elim _ _]
  exact P.map_id _

end

section

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Restricting a section along two mutually inverse inclusions of opens gives it back. -/
theorem modules_presheaf_map_homOfLE_self {U V : X.Opens} (h₁ : V ≤ U) (h₂ : U ≤ V) (m : Γ(M, U)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op m) = m := by
  rw [← ConcreteCategory.comp_apply, presheaf_map_homOfLE_comp_self]
  simp

/-- Restricting a function along two mutually inverse inclusions of opens gives it back. -/
theorem structure_presheaf_map_homOfLE_self {U V : X.Opens} (h₁ : V ≤ U) (h₂ : U ≤ V)
    (r : Γ(X, U)) : X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op r) = r := by
  rw [← ConcreteCategory.comp_apply, presheaf_map_homOfLE_comp_self]
  simp

/-! ### The action on sections of a morphism of restrictions -/

/-- The action of a morphism `M|_O ⟶ N|_O` on the sections over the image `O.ι ''ᵁ U'` of an open
`U'` of `O`. -/
noncomputable def restrictHomApp {O : X.Opens}
    (θ : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι)
    (U' : O.toScheme.Opens) : Γ(M, O.ι ''ᵁ U') ⟶ Γ(N, O.ι ''ᵁ U') :=
  (Scheme.Modules.restrictAppIso O.ι M U').inv ≫ θ.app U' ≫
    (Scheme.Modules.restrictAppIso O.ι N U').hom

/-- `restrictHomApp` commutes with restriction of sections along an inclusion of opens of `O`. -/
theorem restrictHomApp_naturality {O : X.Opens}
    (θ : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι)
    {U' V' : O.toScheme.Opens} (h : U' ≤ V') (m : Γ(M, O.ι ''ᵁ V')) :
    N.presheaf.map (homOfLE (Scheme.Hom.image_mono O.ι h)).op (restrictHomApp θ V' m)
      = restrictHomApp θ U' (M.presheaf.map (homOfLE (Scheme.Hom.image_mono O.ι h)).op m) := by
  unfold restrictHomApp
  simp only [ConcreteCategory.comp_apply]
  rw [← map_restrictAppIso_hom_apply O.ι N (homOfLE h).op, Hom_app_presheaf_map θ h,
    ← restrictAppIso_inv_map_apply O.ι M (homOfLE h).op]

/-! ### The sectionwise family of a morphism of restrictions -/

/-- The action of a morphism `M|_O ⟶ N|_O` on the sections over an open contained in `O`. -/
noncomputable def restrictSections {O : X.Opens}
    (θ : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι)
    (U : X.Opens) (h : U ≤ O) (m : Γ(M, U)) : Γ(N, U) :=
  N.presheaf.map (homOfLE (Scheme.Opens.image_preimage_ι h).ge).op
    (restrictHomApp θ (O.ι ⁻¹ᵁ U) (M.presheaf.map (homOfLE (O.ι.image_preimage_le U)).op m))

/-- The sectionwise family of a morphism of restrictions commutes with restriction of sections along
an inclusion of opens contained in `O`. -/
theorem restrictSections_res {O : X.Opens}
    (θ : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι)
    (U V : X.Opens) (hUV : U ≤ V) (hV : V ≤ O) (m : Γ(M, V)) :
    restrictSections θ U (hUV.trans hV) (M.presheaf.map (homOfLE hUV).op m)
      = N.presheaf.map (homOfLE hUV).op (restrictSections θ V hV m) := by
  unfold restrictSections
  have hp : O.ι ⁻¹ᵁ U ≤ O.ι ⁻¹ᵁ V := Scheme.Hom.preimage_mono _ hUV
  rw [presheaf_map_homOfLE_comp,
    ← presheaf_map_homOfLE_comp (h₁ := O.ι.image_preimage_le V)
      (h₂ := Scheme.Hom.image_mono O.ι hp),
    ← restrictHomApp_naturality θ hp, presheaf_map_homOfLE_comp, presheaf_map_homOfLE_comp]

/-- On the image of an open of `O`, `restrictSections` is the action of the morphism. -/
theorem restrictSections_image {O : X.Opens}
    (θ : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι)
    (U' : O.toScheme.Opens) (h : O.ι ''ᵁ U' ≤ O) (m : Γ(M, O.ι ''ᵁ U')) :
    restrictSections θ (O.ι ''ᵁ U') h m = restrictHomApp θ U' m := by
  unfold restrictSections
  have hle : O.ι ⁻¹ᵁ (O.ι ''ᵁ U') ≤ U' := (O.ι.preimage_image_eq U').le
  rw [show (homOfLE (O.ι.image_preimage_le (O.ι ''ᵁ U')))
      = homOfLE (Scheme.Hom.image_mono O.ι hle) from Subsingleton.elim _ _,
    ← restrictHomApp_naturality θ hle m, modules_presheaf_map_homOfLE_self]

/-! ### Restriction to a smaller open, and the restriction of a global morphism -/

/-- The action on sections of the restriction of a morphism `φ : M ⟶ N` to `O` is the action of `φ`
on the sections over the image. -/
theorem restrictHomApp_restrictFunctor_map (O : X.Opens) (φ : M ⟶ N)
    (U' : O.toScheme.Opens) (m : Γ(M, O.ι ''ᵁ U')) :
    restrictHomApp ((Scheme.Modules.restrictFunctor O.ι).map φ) U' m = φ.app (O.ι ''ᵁ U') m := by
  unfold restrictHomApp
  exact ConcreteCategory.comp_apply _ _ _

/-- The sectionwise family of the restriction of a morphism `φ : M ⟶ N` to `O` is the action of `φ`
on sections. -/
@[simp]
theorem restrictSections_restrictFunctor_map (O : X.Opens) (φ : M ⟶ N) (U : X.Opens)
    (h : U ≤ O) (m : Γ(M, U)) :
    restrictSections ((Scheme.Modules.restrictFunctor O.ι).map φ) U h m = φ.app U m := by
  unfold restrictSections
  rw [restrictHomApp_restrictFunctor_map, ← Hom_app_presheaf_map φ (O.ι.image_preimage_le U) m,
    modules_presheaf_map_homOfLE_self]

end

end DCAG.AlgebraicGeometry.ModuleLimits
