/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/DenominatorQuotients/RatioPullback.lean
StacksFrontier/AlgebraicGeometry/Chow/DenominatorQuotients/ComponentRatio.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import SchemeTheory.Divisors.Meromorphic.SectionPullback
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk

/-!
# The pullback of a stalk basis

A generator of a stalk of a module of rank one pulls back to a generator of the stalk of the
pullback.

## Main definitions

* `AlgebraicGeometry.valOn`: a sheaf of `𝒪_Z`-modules read as a presheaf of modules over the
  structure sheaf in the syntactic form at which Mathlib registers the action of `𝒪_Z(V)` on the
  sections over `V`; instance search does not cross between this form and
  `AlgebraicGeometry.LocallyRingedSpace.ringCatSheaf`.

## Main results

* `AlgebraicGeometry.bijective_smul_of_isBaseChange`: if `M` is generated freely over `A` by `m`,
  and `j : M ⟶ N` exhibits `N` as the base change of `M` along `A ⟶ B`, then `N` is generated freely
  over `B` by `j m`.
* `AlgebraicGeometry.bijective_smul_germ_pullbackUnit'`: the pullback of a free generator generates
  the stalk of the pullback freely.
* `DCAG.Chow.isStalkBasis_pullbackUnit`: if the germ of `e` at `ι z` is a basis of the stalk of `ℒ`
  there, then the germ at `z` of the pullback of `e` is a basis of the stalk of `ι^* ℒ`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace Topology

namespace AlgebraicGeometry

/-- A sheaf of `𝒪_Z`-modules read as a presheaf of modules over the structure sheaf in the syntactic
form at which Mathlib registers the action of `𝒪_Z(V)` on the sections over `V`; instance search
does not cross between this form and `AlgebraicGeometry.LocallyRingedSpace.ringCatSheaf`. -/
abbrev valOn {Z : LocallyRingedSpace.{u}}
    (N : SheafOfModules.{u} (LocallyRingedSpace.ringCatSheaf Z)) :
    PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat) := N.val

variable {X Y : LocallyRingedSpace.{u}} {f : X ⟶ Y}
  (F : SheafOfModules.{u} (LocallyRingedSpace.ringCatSheaf Y))

/-- If `M` is generated freely over `A` by `m`, and `j : M ⟶ N` exhibits `N` as the base change of
`M` along `A ⟶ B`, then `N` is generated freely over `B` by `j m`. -/
theorem bijective_smul_of_isBaseChange {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module B N] [IsScalarTower A B N] {j : M →ₗ[A] N} (h : IsBaseChange B j) {m : M}
    (hm : Function.Bijective fun c : A ↦ c • m) :
    Function.Bijective fun z : B ↦ z • j m := by
  let u : A ≃ₗ[A] M := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M m) hm
  have hu : u 1 = m := one_smul A m
  have h1 : (fun z : B ↦ z ⊗ₜ[A] m) =
      (LinearEquiv.lTensor B u) ∘ (TensorProduct.rid A B).symm := by
    funext z
    change z ⊗ₜ[A] m = (LinearEquiv.lTensor B u) ((TensorProduct.rid A B).symm z)
    rw [TensorProduct.rid_symm_apply, LinearEquiv.lTensor_tmul, hu]
  have h2 : (fun z : B ↦ z • j m) = h.equiv ∘ (fun z : B ↦ z ⊗ₜ[A] m) :=
    funext fun z ↦ (h.equiv_tmul z m).symm
  rw [h2, h1]
  exact h.equiv.bijective.comp
    ((LinearEquiv.lTensor B u).bijective.comp (TensorProduct.rid A B).symm.bijective)

/-- Mathlib's module structure on the stalk of a presheaf of modules over a presheaf of commutative
rings, named so that it can be given priority. -/
abbrev mathlibStalkModule' {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (t : T) :
    Module ↑(R.stalk t) ↑(TopCat.Presheaf.stalk N.presheaf t) :=
  inferInstance

attribute [local instance 10000] mathlibStalkModule'

/-- The pullback of a free generator generates the stalk of the pullback freely. -/
theorem bijective_smul_germ_pullbackUnit' (f : X ⟶ Y)
    (G : SheafOfModules.{u} (LocallyRingedSpace.ringCatSheaf Y)) (x : X) (V : Opens Y)
    (hx : f.toShHom.hom.base x ∈ V) (g : (valOn G).obj (op V))
    (hg : Function.Bijective fun c : Y.presheaf.stalk (f.toShHom.hom.base x) ↦
      c • DCAG.ModuleStalk.germ (valOn G) V (f.toShHom.hom.base x) hx g) :
    Function.Bijective fun c : X.presheaf.stalk x ↦
      c • DCAG.ModuleStalk.germ
        (valOn ((RingedSpaceModuleAdjunction.modulePullback f.toShHom).obj G))
        ((RingedSpaceModuleAdjunction.opensMap f.toShHom).obj V) x hx
        (DCAG.RingedSpace.pullbackUnit f.toShHom G (op V) g) := by
  let : Algebra ↑(Y.presheaf.stalk (f.toShHom.hom.base x)) ↑(X.presheaf.stalk x) :=
    (f.toShHom.hom.stalkMap x).hom.toAlgebra
  obtain ⟨e, he⟩ :=
    RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv f.toShHom G x
  have hbc : IsBaseChange ↑(X.presheaf.stalk x)
      (TensorProduct.mk ↑(Y.presheaf.stalk (f.toShHom.hom.base x)) ↑(X.presheaf.stalk x)
        ↑(TopCat.Presheaf.stalk (DCAG.ModuleStalk.presheafOn (valOn G))
          (f.toShHom.hom.base x)) 1) :=
    TensorProduct.isBaseChange _ _ _
  have hkey : (fun c : ↑(X.presheaf.stalk x) ↦
        c • DCAG.ModuleStalk.germ
          (valOn ((RingedSpaceModuleAdjunction.modulePullback f.toShHom).obj G))
          ((RingedSpaceModuleAdjunction.opensMap f.toShHom).obj V) x hx
          (DCAG.RingedSpace.pullbackUnit f.toShHom G (op V) g)) =
      e.symm ∘ (fun z : ↑(X.presheaf.stalk x) ↦
        z • ((1 : ↑(X.presheaf.stalk x)) ⊗ₜ[↑(Y.presheaf.stalk (f.toShHom.hom.base x))]
          DCAG.ModuleStalk.germ (valOn G) V (f.toShHom.hom.base x) hx g)) := by
    funext c
    change c • DCAG.ModuleStalk.germ
          (valOn ((RingedSpaceModuleAdjunction.modulePullback f.toShHom).obj G))
          ((RingedSpaceModuleAdjunction.opensMap f.toShHom).obj V) x hx
          (DCAG.RingedSpace.pullbackUnit f.toShHom G (op V) g)
        = e.symm (c • ((1 : ↑(X.presheaf.stalk x))
          ⊗ₜ[↑(Y.presheaf.stalk (f.toShHom.hom.base x))]
          DCAG.ModuleStalk.germ (valOn G) V (f.toShHom.hom.base x) hx g))
    rw [LinearEquiv.map_smul e.symm]
    exact congrArg (c • ·) ((LinearEquiv.eq_symm_apply e).mpr (he V hx g))
  rw [hkey]
  exact e.symm.bijective.comp (bijective_smul_of_isBaseChange hbc hg)

end AlgebraicGeometry

namespace DCAG.Chow

/-- If the germ of `e` at `ι z` is a basis of the stalk of `ℒ` there, then the germ at `z` of the
pullback of `e` is a basis of the stalk of `ι^* ℒ`. -/
theorem isStalkBasis_pullbackUnit {W X : Scheme.{u}} (ι : W ⟶ X) (L : X.Modules) {V : X.Opens}
    {z : W} (hz : ι.base z ∈ V) (e : Γ(L, V))
    (he : DCAG.Divisors.IsStalkBasis L (ι.base z) ((L.presheaf.germ V (ι.base z) hz).hom e)) :
    DCAG.Divisors.IsStalkBasis ((Scheme.Modules.pullback ι).obj L) z
      ((((Scheme.Modules.pullback ι).obj L).presheaf.germ (ι ⁻¹ᵁ V) z hz).hom
        (DCAG.RingedSpace.pullbackUnit ι.toLRSHom.toShHom L (op V) e)) :=
  AlgebraicGeometry.bijective_smul_germ_pullbackUnit' ι.toLRSHom L z V hz e he

end DCAG.Chow
