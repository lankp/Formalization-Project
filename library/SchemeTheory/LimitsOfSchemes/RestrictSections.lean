/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/RestrictSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.HomGlue

/-!
# Morphisms between the restrictions to an open, and their action on sections

A morphism `θ : M|_O ⟶ N|_O` between the restrictions of two sheaves of modules to an open `O`
of a scheme carries the same information as its *action on sections*: a family of maps
`Γ(M, U) → Γ(N, U)`, one for every open `U ≤ O`, which is additive, `Γ(X, U)`-homogeneous and
compatible with restriction along inclusions of opens.  This file sets up that dictionary.

It is what a Zariski-glueing argument for [Stacks Project, Tag 01ZR] (2) needs: the glueing
tool `DCAG.AlgebraicGeometry.ModuleLimits.exists_hom_app_eq_of_cover` consumes *sectionwise*
data, whereas the descent of a morphism over one member of an affine covering produces a
*morphism of restrictions*, and the two presentations are related by exactly the transport
proved here.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.restrictHomApp`: the action of `θ` on the sections over
  the image `O.ι ''ᵁ U'` of an open of `O`, written in the ambient scheme's spelling.
* `DCAG.AlgebraicGeometry.ModuleLimits.restrictSections`: the action of `θ` on the sections
  over an open `U` of the ambient scheme contained in `O`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.restrictSections_add`,
  `restrictSections_smul`, `restrictSections_res`: the sectionwise family of a morphism of
  restrictions is additive, homogeneous and compatible with restriction, which is exactly the
  data the glueing tool asks for.
* `DCAG.AlgebraicGeometry.ModuleLimits.restrictSections_restrictFunctor_map`: the sectionwise
  family of the restriction of a morphism defined on all of `X` is that morphism's own action on
  sections.

## Implementation notes

For `U ≤ O` the open `O.ι ''ᵁ (O.ι ⁻¹ᵁ U)` is *equal* to `U` but not definitionally so, which is
why `restrictSections` cannot be `θ.app (O.ι ⁻¹ᵁ U)` on the nose.  No `eqToHom` and no cast is
needed to repair this: the two inclusions between `U` and `O.ι ''ᵁ (O.ι ⁻¹ᵁ U)` both exist, so
the two restriction maps of the presheaf along them are available, and
`modules_presheaf_map_homOfLE_self` says they are mutually inverse.  `restrictSections` is the
middle one conjugated by that pair.

The second shape point is that the sections of `M.restrict O.ι` over `U'` are the sections of
`M` over `O.ι ''ᵁ U'` only up to an unfolding that is **not** available at reducible
transparency, so a `rw` on a goal that mixes the two spellings fails with
`Application type mismatch` — Mathlib provides
`AlgebraicGeometry.Scheme.Modules.restrictAppIso`, the identity isomorphism between them, for
exactly this reason, and every statement here is written on the ambient side of it.  Writing a
section type as `Γ(M.restrict O.ι, U')` instead is not merely inconvenient: unifying it against
`Γ(M, ?U)` exhausts the heartbeat budget, where the same step in the `Γ(M, O.ι ''ᵁ U')` spelling
costs four thousand heartbeats.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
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

/-- Restricting a section along two mutually inverse inclusions of opens does nothing. -/
theorem modules_presheaf_map_homOfLE_self {U V : X.Opens} (h₁ : V ≤ U) (h₂ : U ≤ V) (m : Γ(M, U)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op m) = m := by
  rw [← ConcreteCategory.comp_apply, presheaf_map_homOfLE_comp_self]
  simp

/-- Restricting a function along two mutually inverse inclusions of opens does nothing. -/
theorem structure_presheaf_map_homOfLE_self {U V : X.Opens} (h₁ : V ≤ U) (h₂ : U ≤ V)
    (r : Γ(X, U)) : X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op r) = r := by
  rw [← ConcreteCategory.comp_apply, presheaf_map_homOfLE_comp_self]
  simp

/-! ### The action on sections of a morphism of restrictions -/

/-- The action on sections of a morphism between the restrictions of `M` and `N` to an open
`O`, written in the ambient scheme's spelling: the sections of `M.restrict O.ι` over an open
`U'` of `O` are the sections of `M` over `O.ι ''ᵁ U'`. -/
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

/-- The action on sections of a morphism of the restrictions to `O`, indexed by the opens of
the ambient scheme contained in `O`. -/
noncomputable def restrictSections {O : X.Opens}
    (θ : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι)
    (U : X.Opens) (h : U ≤ O) (m : Γ(M, U)) : Γ(N, U) :=
  N.presheaf.map (homOfLE (image_preimage_of_le h).ge).op
    (restrictHomApp θ (O.ι ⁻¹ᵁ U) (M.presheaf.map (homOfLE (O.ι.image_preimage_le U)).op m))

/-- The sectionwise family of a morphism of restrictions commutes with restriction of sections
along an inclusion of opens contained in `O`. -/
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

/-- On the image of an open of `O`, the sectionwise family is the morphism's own action. -/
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

/-- The action on sections of the restriction of a morphism `φ : M ⟶ N` to `O` is the action of
`φ` on the sections over the image. -/
theorem restrictHomApp_restrictFunctor_map (O : X.Opens) (φ : M ⟶ N)
    (U' : O.toScheme.Opens) (m : Γ(M, O.ι ''ᵁ U')) :
    restrictHomApp ((Scheme.Modules.restrictFunctor O.ι).map φ) U' m = φ.app (O.ι ''ᵁ U') m := by
  unfold restrictHomApp
  simp only [ConcreteCategory.comp_apply]
  rfl

/-- The sectionwise family of the restriction of a morphism `φ : M ⟶ N` to `O` is the action of
`φ` on sections. -/
@[simp]
theorem restrictSections_restrictFunctor_map (O : X.Opens) (φ : M ⟶ N) (U : X.Opens)
    (h : U ≤ O) (m : Γ(M, U)) :
    restrictSections ((Scheme.Modules.restrictFunctor O.ι).map φ) U h m = φ.app U m := by
  unfold restrictSections
  rw [restrictHomApp_restrictFunctor_map, ← Hom_app_presheaf_map φ (O.ι.image_preimage_le U) m,
    modules_presheaf_map_homOfLE_self]

end

end DCAG.AlgebraicGeometry.ModuleLimits

end
