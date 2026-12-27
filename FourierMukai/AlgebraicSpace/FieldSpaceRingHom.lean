/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBaseCohomology
import StacksFrontier.AlgebraicGeometry.Quot.TwistedEulerFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.GlobalSectionsTerminalChart
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAffineDerivedSectionsFinrank

/-!
# Morphisms between spectra of fields as algebraic spaces

A morphism `Spec L ⟶ Spec k` of algebraic spaces over a base, for fields `k` and `L`, is the same as
a homomorphism `k →+* L` compatible with the morphisms to the base.  By this homomorphism the global
sections of the structure sheaf of `Spec L` are the `k`-vector space `L`.

## Main definitions

* `FourierMukai.AlgebraicSpace.fieldSpaceRingHom`: the homomorphism of fields.

## Main results

* `FourierMukai.AlgebraicSpace.specMap_fieldSpaceRingHom`: it induces the given morphism.
* `FourierMukai.AlgebraicSpace.nonempty_globalSections_fieldSpace_linearEquiv`: the global sections
  of the structure sheaf of `Spec L` are `L`.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k L : Type u} [Field k]
  [Field L] {hk : B.Contains (Spec (.of k))} {hL : B.Contains (Spec (.of L))}
  {σ : Spec (.of k) ⟶ S} {τ : Spec (.of L) ⟶ S}

/-- The homomorphism of fields `k →+* L` of a morphism `Spec L ⟶ Spec k` of algebraic spaces. -/
noncomputable def fieldSpaceRingHom (g : fieldSpace hS hL τ ⟶ fieldSpace hS hk σ) : k →+* L :=
  (Spec.preimage ((BigFppfOver.toScheme B S hS).map (Yoneda.fullyFaithful.preimage g.hom))).hom

/-- The homomorphism of fields of a morphism `Spec L ⟶ Spec k` induces this morphism. -/
theorem specMap_fieldSpaceRingHom (g : fieldSpace hS hL τ ⟶ fieldSpace hS hk σ) :
    Spec.map (CommRingCat.ofHom (fieldSpaceRingHom g)) =
      (BigFppfOver.toScheme B S hS).map (Yoneda.fullyFaithful.preimage g.hom) :=
  Spec.map_preimage _

/-- The homomorphism of fields of the identity is the identity. -/
@[simp]
theorem fieldSpaceRingHom_id : fieldSpaceRingHom (𝟙 (fieldSpace hS hk σ)) = .id k := by
  refine congrArg CommRingCat.Hom.hom (Spec.map_injective (?_ :
    Spec.map (CommRingCat.ofHom (fieldSpaceRingHom _)) = Spec.map (𝟙 (.of k))))
  refine (specMap_fieldSpaceRingHom _).trans (.trans ?_ (Spec.map_id _).symm)
  exact (congrArg (BigFppfOver.toScheme B S hS).map (Yoneda.fullyFaithful.preimage_id
    (X := fieldObject hS hk σ))).trans ((BigFppfOver.toScheme B S hS).map_id _)

/-- The value at the identity chart of `Spec L` of the global function that a morphism
`g : Spec L ⟶ Spec k` attaches to a scalar `c` is the image of `c` in `L`. -/
private theorem globalSectionsChartEval_smallerBaseRingHom
    (g : fieldSpace hS hL τ ⟶ fieldSpace hS hk σ) (c : k) :
    (Scheme.ΓSpecIso (.of L)).hom (globalSectionsChartEval B S hS (fieldSpace hS hL τ)
      (schemeSpaceSelfChart (fieldObject hS hL τ))
        (smallerBaseRingHom B S hS (fieldSpace hS hL τ) k hk ⟨σ⟩ g.hom c)) =
      fieldSpaceRingHom g c := by
  have h : chartToScheme B S hS (fieldSpace hS hL τ).1 g.hom
      (schemeSpaceSelfChart (fieldObject hS hL τ)) = Yoneda.fullyFaithful.preimage g.hom :=
    congrArg Yoneda.fullyFaithful.preimage (Category.id_comp g.hom)
  have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (fieldSpaceRingHom g))) ((Scheme.ΓSpecIso (.of k)).inv c)
  refine (congrArg (fun q : Spec (.of L) ⟶ Spec (.of k) ↦ (Scheme.ΓSpecIso (.of L)).hom
    ((Scheme.Γ.map q.op).hom ((Scheme.ΓSpecIso (.of k)).inv c)))
      ((congrArg (BigFppfOver.toScheme B S hS).map h).trans
        (specMap_fieldSpaceRingHom g).symm)).trans ?_
  refine this.trans (congrArg (fieldSpaceRingHom g) ?_)
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id c

/-- The global sections of the structure sheaf of `Spec L` are, as a `k`-vector space along a
morphism `g : Spec L ⟶ Spec k`, the `k`-vector space `L`. -/
theorem nonempty_globalSections_fieldSpace_linearEquiv [Algebra k L]
    (g : fieldSpace hS hL τ ⟶ fieldSpace hS hk σ) (hg : fieldSpaceRingHom g = algebraMap k L) :
    Nonempty ((ModuleCat.restrictScalars
      (smallerBaseRingHom B S hS (fieldSpace hS hL τ) k hk ⟨σ⟩ g.hom)).obj
        ((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
          (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
            (fieldSpace hS hL τ).1 (fieldSpace hS hL τ).2).O)).obj
              (SheafOfModules.unit (structureRingSheaf B S hS (fieldSpace hS hL τ)))) ≃ₗ[k] L) := by
  let e₁ := globalSectionsUnitLinearEquiv (structureRingSheaf B S hS (fieldSpace hS hL τ))
  let e₂ := (globalSectionsChartRingEquiv B S hS (fieldSpace hS hL τ)
    (isTerminal_of_isIso_chart B S hS _ (schemeSpaceSelfChart (fieldObject hS hL τ)))).trans
      (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv
  refine ⟨{ e₁.toAddEquiv.trans e₂.toAddEquiv with
    map_smul' := fun c s ↦ ?_ }⟩
  have h : e₂ (smallerBaseRingHom B S hS (fieldSpace hS hL τ) k hk ⟨σ⟩ g.hom c) =
      algebraMap k L c :=
    (globalSectionsChartEval_smallerBaseRingHom g c).trans (congrArg (· c) hg)
  exact (congrArg e₂ (e₁.map_smul _ s)).trans ((e₂.map_mul _ _).trans
    ((congrArg (· * e₂ (e₁ s)) h).trans (Algebra.smul_def c _).symm))

end FourierMukai.AlgebraicSpace
