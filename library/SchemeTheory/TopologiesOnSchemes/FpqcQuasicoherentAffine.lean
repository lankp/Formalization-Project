/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FpqcQuasicoherentAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.TopologiesOnSchemes.ZariskiQuasicoherentSheaf

/-!
# Sections of a pullback between affine schemes

For a ring map `φ : R ⟶ T` and a quasi-coherent module `F` on `Spec R`, the pullback of sections
`Γ(F, ⊤) ⟶ Γ((Spec φ)⁺ F, ⊤)` is `m ↦ 1 ⊗ m` under the isomorphism of the target with `T ⊗[R] Γ(F,
⊤)`.

## Main definitions

* `DCAG.Sites.specSectionsMap`: the pullback of sections, as a morphism of `R`-modules.

## Main results

* `DCAG.Sites.sectionsPullbackIso_specSectionsMap`: its value under this isomorphism.

## Implementation notes

The proofs are on elements: `Γ((pushforward j).obj N, ⊤)` and `Γ(N, ⊤)` agree by `rfl` only, and
`rw` does not see it.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct ChangeOfRings
open Scheme.Modules

universe u

namespace DCAG.Sites

open DCAG.AlgebraicGeometry.SectionsColimit

section Sections

variable {R T : CommRingCat.{u}} (φ : R ⟶ T)

/-- The pullback of global sections along `Spec.map φ`, as a morphism of `R`-modules. -/
noncomputable def specSectionsMap (F : (Spec R).Modules) :
    moduleSpecΓFunctor.obj F ⟶
      (pullbackSections φ).obj ((pullback (Spec.map φ)).obj F) :=
  moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app F)

/-- A morphism of modules on `Spec T` and its direct image along `Spec.map φ` are the same map on
global sections. -/
lemma moduleSpecΓFunctor_map_pushforward_apply {N N' : (Spec T).Modules} (h : N ⟶ N')
    (y : ToType (moduleSpecΓFunctor.obj ((pushforward (Spec.map φ)).obj N))) :
    moduleSpecΓFunctor.map ((pushforward (Spec.map φ)).map h) y =
      moduleSpecΓFunctor.map h y := rfl

/-- The pullback of global sections is natural in the module. -/
lemma specSectionsMap_naturality {F F' : (Spec R).Modules} (ν : F ⟶ F')
    (m : ToType (moduleSpecΓFunctor.obj F)) :
    specSectionsMap φ F' (moduleSpecΓFunctor.map ν m) =
      moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map ν) (specSectionsMap φ F m) := by
  have h2 := congrArg moduleSpecΓFunctor.map
    ((pullbackPushforwardAdjunction (Spec.map φ)).unit.naturality ν)
  rw [Functor.map_comp, Functor.map_comp] at h2
  have h3 := ConcreteCategory.congr_hom h2 m
  simp only [ConcreteCategory.comp_apply, Functor.comp_map, Functor.id_map] at h3
  rwa [moduleSpecΓFunctor_map_pushforward_apply] at h3

/-- For a quasi-coherent module `F` on `Spec R`, the inverse of
`AlgebraicGeometry.Scheme.Modules.fromTildeΓ` is, on global sections, the unit of the adjunction of
`~` and `Γ`. -/
lemma moduleSpecΓFunctor_map_fromTildeΓ_inv_apply (F : (Spec R).Modules) [F.IsQuasicoherent]
    (m : ToType (moduleSpecΓFunctor.obj F)) :
    moduleSpecΓFunctor.map (asIso (fromTildeΓ F)).inv m =
      tilde.adjunction.unit.app (moduleSpecΓFunctor.obj F) m := by
  refine (ConcreteCategory.bijective_of_isIso
    (moduleSpecΓFunctor.map (fromTildeΓ F))).1 ?_
  have h1 : moduleSpecΓFunctor.map (asIso (fromTildeΓ F)).inv ≫
      moduleSpecΓFunctor.map (fromTildeΓ F) = 𝟙 _ :=
    (moduleSpecΓFunctor.mapIso (asIso (fromTildeΓ F))).inv_hom_id
  exact (ConcreteCategory.congr_hom h1 m).trans
    (ConcreteCategory.congr_hom (tilde.adjunction.right_triangle_components (Y := F)) m).symm

/-- The pullback of global sections of `M^~` along `Spec.map φ` is `m ↦ 1 ⊗ m`. -/
theorem tildeSectionsPullbackIso_specSectionsMap (M : ModuleCat.{u} R) (m : ToType M) :
    (tildeSectionsPullbackIso φ M).hom
        (specSectionsMap φ ((tilde.functor R).obj M) ((tilde.adjunction.unit.app M) m)) =
      (1 : T) ⊗ₜ[(R : Type u), φ.hom] m := by
  have h : (tildePullbackAdjunction φ).unit.app M ≫
      (pullbackSections φ).map ((tildePullbackIso φ).hom.app M) =
      (extendScalarsTildeAdjunction φ).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ M
  have h1 : (tildePullbackAdjunction φ).unit.app M =
      tilde.adjunction.unit.app M ≫ specSectionsMap φ ((tilde.functor R).obj M) :=
    Adjunction.comp_unit_app _ _ _
  have h3 : (extendScalarsTildeAdjunction φ).unit.app M m =
      tilde.adjunction.unit.app ((ModuleCat.extendScalars φ.hom).obj M)
        ((1 : T) ⊗ₜ[(R : Type u), φ.hom] m) := rfl
  have he := ConcreteCategory.congr_hom h m
  rw [h1, h3] at he
  simp only [ConcreteCategory.comp_apply] at he
  have hts : ∀ z, (tildeSectionsPullbackIso φ M).hom z =
      (tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars φ.hom).obj M)).inv
        (moduleSpecΓFunctor.map ((tildePullbackIso φ).hom.app M) z) := fun _ ↦ rfl
  exact (hts _).trans ((congrArg (ConcreteCategory.hom
      (tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars φ.hom).obj M)).inv) he).trans
    (ConcreteCategory.congr_hom
      (tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars φ.hom).obj M)).hom_inv_id _))

/-- The pullback of global sections of a quasi-coherent module along `Spec.map φ` is `m ↦ 1 ⊗ m`. -/
theorem sectionsPullbackIso_specSectionsMap (F : (Spec R).Modules) [F.IsQuasicoherent]
    (m : ToType (moduleSpecΓFunctor.obj F)) :
    (sectionsPullbackIso φ F).hom (specSectionsMap φ F m) =
      (1 : T) ⊗ₜ[(R : Type u), φ.hom] m := by
  have hsp : ∀ z, (sectionsPullbackIso φ F).hom z =
      (tildeSectionsPullbackIso φ (moduleSpecΓFunctor.obj F)).hom
        (moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map
          (asIso (fromTildeΓ F)).inv) z) := fun _ ↦ rfl
  refine (hsp _).trans ?_
  rw [← specSectionsMap_naturality, moduleSpecΓFunctor_map_fromTildeΓ_inv_apply]
  exact tildeSectionsPullbackIso_specSectionsMap φ (moduleSpecΓFunctor.obj F) m

end Sections

end DCAG.Sites
