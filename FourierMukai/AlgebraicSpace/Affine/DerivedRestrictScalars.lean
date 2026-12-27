/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Affine.DerivedEquivalence
public import FourierMukai.AlgebraicSpace.ZariskiSite.Morphisms
public import FourierMukai.Mates.EquivalenceOn
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.GlobalDerivedHomBaseChange

/-!
# Derived pullback and direct image for a homomorphism of rings

Let `g : X' ⟶ X` be a morphism of affine schemes with rings of global functions `A'` and `A`, and
let `A ⟶ A'` be the corresponding homomorphism. Under the equivalences `D(A) ≌ D_qc(X)` and
`D(A') ≌ D_qc(X')`, the functor `Lg^*` corresponds to `- ⊗^L_A A'` and `Rg_*` to the restriction of
scalars, and the units and the counits of the two adjunctions correspond to each other.

## Main definitions

* `FourierMukai.AlgebraicSpace.Affine.derivedAssociatedPullIso`: the isomorphism
  `Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')`.
* `FourierMukai.AlgebraicSpace.Affine.derivedAssociatedPushMap`: its mate
  `Φ ∘ res ⟶ Rg_* ∘ Φ'`.

## Main results

* `FourierMukai.AlgebraicSpace.Affine.isIso_derivedAssociatedPushMap_and_unit_and_counit`: the mate
  is an isomorphism, and the units and the counits correspond to each other.

## References

* [Lan26m] P. Lank, Lemma 2.6.
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open FourierMukai.CategoricalPreliminaries FourierMukai.Equivalence FourierMukai.Mates

namespace FourierMukai.AlgebraicSpace.Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U' U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- The functor `- ⊗^L_A A' : D(A) ⥤ D(A')` for a morphism `g : X' ⟶ X` of affine schemes with rings
of global functions `A'` and `A`: AxiomMath's `representedAffineDerivedExtension`. -/
def derivedExtendScalars : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ⥤
    DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤)) :=
  (representedAffineDerivedExtension B S hS g).functor

/-- The restriction of scalars `D(A') ⥤ D(A)` for a morphism `g : X' ⟶ X` of affine schemes with
rings of global functions `A'` and `A`. -/
def derivedRestrictScalars : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤)) ⥤
    DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) :=
  (ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS g).hom).mapDerivedCategory

/-- The adjunction between `- ⊗^L_A A'` and the restriction of scalars: AxiomMath's
`totalDerivedExtensionScalarsAdjunction` ([Stacks, Tag 0GMT]). -/
def derivedExtendRestrictScalarsAdj : derivedExtendScalars g ⊣ derivedRestrictScalars g :=
  RingTheory.TorIndependence.totalDerivedExtensionScalarsAdjunction
    (representedAffineCommRingCatHom B S hS g).hom

/-- The isomorphism `Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')` for a morphism `g : X' ⟶ X` of affine schemes:
AxiomMath's `representedAffineDerivedBaseChangeIso`. -/
def derivedAssociatedPullIso : derivedAssociated U ⋙ pull (schemeSpaceMap g) ≅
    derivedExtendScalars g ⋙ derivedAssociated U' :=
  representedAffineDerivedBaseChangeIso B S hS g

/-- The morphism `Φ ∘ res ⟶ Rg_* ∘ Φ'`, the mate of `Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')` with respect to
the adjunctions `- ⊗^L_A A' ⊣ res` and `Lg^* ⊣ Rg_*`. -/
def derivedAssociatedPushMap : derivedRestrictScalars g ⋙ derivedAssociated U ⟶
    derivedAssociated U' ⋙ push (schemeSpaceMap g) :=
  mate (derivedExtendRestrictScalarsAdj g) (pullPushAdj (schemeSpaceMap g))
    (derivedAssociatedPullIso g).hom

/-- The mate `Φ ∘ res ⟶ Rg_* ∘ Φ'` is an isomorphism: the adjunction `Lg^* ⊣ Rg_*` restricts to the
categories `D_qc`, on which `Φ` and `Φ'` are equivalences. -/
instance isIso_derivedAssociatedPushMap : IsIso (derivedAssociatedPushMap g) :=
  have (M : _) : IsIso ((derivedAssociatedPushMap g).app M) :=
    isIso_mate_app_of_isEquivalenceOn (PA := ⊤) (PB := ⊤) _ _ (derivedAssociatedPullIso g).hom
      (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).1
      (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U').1
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (BaseChange.dqc_pull (schemeSpaceMap g))
      (BaseChange.dqc_push (schemeSpaceMap g)
        (isQuasiCompact_yoneda_map_of_quasiCompact B S hS g inferInstance)
        ((isQuasiSeparated_yoneda_map_iff B S hS g).2 inferInstance)) M trivial
  NatIso.isIso_of_isIso_app _

/-- **Lemma 2.6** (`lem:sites-affine`), (4), the functors: for a morphism `g : X' ⟶ X` of affine
schemes with rings of global functions `A'` and `A`, there are isomorphisms
`Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')` and `Φ ∘ res ≅ Rg_* ∘ Φ'`.

Source statement: "Let $A \to A^\prime$ be a ring homomorphism. Denote by
$g\colon \operatorname{Spec}(A^\prime) \to \operatorname{Spec}(A)$ the corresponding morphism. Under
the equivalences of [(1)], $\mathbf{L}g^\ast$ corresponds to $- \otimes^{\mathbf{L}}_A A^\prime$ and
$\mathbf{R}g_\ast$ to the restriction of scalars $D(A^\prime) \to D(A)$. [...]" -/
@[paper Lan26m "lem:sites-affine-morphism" "(the functors)"]
theorem nonempty_derivedAssociated_comp_pull_iso_and_comp_push_iso :
    Nonempty (derivedAssociated U ⋙ pull (schemeSpaceMap g) ≅
        derivedExtendScalars g ⋙ derivedAssociated U') ∧
      Nonempty (derivedRestrictScalars g ⋙ derivedAssociated U ≅
        derivedAssociated U' ⋙ push (schemeSpaceMap g)) :=
  ⟨⟨derivedAssociatedPullIso g⟩, ⟨asIso (derivedAssociatedPushMap g)⟩⟩

/-- **Lemma 2.6** (`lem:sites-affine`), (4): let `θ : Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')` be the
isomorphism of `derivedAssociatedPullIso`. Its mate `ρ : Φ ∘ res ⟶ Rg_* ∘ Φ'` is an isomorphism, and
these two isomorphisms identify the units and the counits:
`ρ_{M ⊗^L A'} ∘ Φ(η_M) = Rg_*(θ_M) ∘ η_{Φ(M)}` for `M ∈ D(A)`, and
`Φ'(ε_N) ∘ θ_{res N} = ε_{Φ'(N)} ∘ Lg^*(ρ_N)` for `N ∈ D(A')`. Every object of `D_qc(X)` and of
`D_qc(X')` is isomorphic to some `Φ(M)` and some `Φ'(N)`, by (1).

Source statement: "[...] Moreover, these correspondences identify the unit and the counit of the
adjunction between $\mathbf{L}g^\ast$ and $\mathbf{R}g_\ast$ on $D_{\operatorname{qc}}$ with those
of the adjunction between $- \otimes^{\mathbf{L}}_A A^\prime$ and the restriction of scalars." -/
@[paper Lan26m "lem:sites-affine-morphism"]
theorem isIso_derivedAssociatedPushMap_and_unit_and_counit :
    IsIso (derivedAssociatedPushMap g) ∧
      (∀ M, (derivedAssociated U).map ((derivedExtendRestrictScalarsAdj g).unit.app M) ≫
          (derivedAssociatedPushMap g).app ((derivedExtendScalars g).obj M) =
        (pullPushAdj (schemeSpaceMap g)).unit.app ((derivedAssociated U).obj M) ≫
          (push (schemeSpaceMap g)).map ((derivedAssociatedPullIso g).hom.app M)) ∧
      ∀ N, (derivedAssociatedPullIso g).hom.app ((derivedRestrictScalars g).obj N) ≫
          (derivedAssociated U').map ((derivedExtendRestrictScalarsAdj g).counit.app N) =
        (pull (schemeSpaceMap g)).map ((derivedAssociatedPushMap g).app N) ≫
          (pullPushAdj (schemeSpaceMap g)).counit.app ((derivedAssociated U').obj N) :=
  ⟨inferInstance, map_unit_comp_mate_app _ _ _, fun N ↦
    (map_mate_app_comp_counit (derivedExtendRestrictScalarsAdj g) (pullPushAdj (schemeSpaceMap g))
      (derivedAssociatedPullIso g).hom N).symm⟩

end FourierMukai.AlgebraicSpace.Affine
