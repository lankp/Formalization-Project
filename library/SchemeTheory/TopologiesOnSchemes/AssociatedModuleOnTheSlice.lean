/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AssociatedModuleOnTheSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite

/-!
# The associated module on a slice as a presheaf of modules over a fixed ring

Let `S` be a scheme, `F` a quasi-coherent module on `S` and `U` an object of `Over S`. On the
objects over `U` the sections `Γ(T, F_T)` of the presheaf `Fᵃ` associated with `F` are modules over
`Γ(U, 𝒪)`.

## Main definitions

* `DCAG.Sites.sliceAssociatedModuleCat`: the presheaf of `Γ(U, 𝒪)`-modules on `Over U`.
* `DCAG.Sites.sliceAssociatedModuleCatForget₂Iso`: its underlying presheaf of abelian groups is the
  restriction of `Fᵃ`.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace DCAG.Sites

open AlgebraicGeometry

variable {S : Scheme.{u}} (F : S.Modules) [F.IsQuasicoherent] (U : Over S)

/-- The action of `Γ(U, 𝒪)` on the sections of `Fᵃ` over an object `Z ⟶ U`: that of `Γ(Z, 𝒪)`,
restricted along `Γ(U, 𝒪) ⟶ Γ(Z, 𝒪)`. -/
@[instance_reducible]
def sliceAssociatedPresheafModule (Z : (Over U)ᵒᵖ) :
    Module (Γ(U.left, ⊤) : Type u)
      ((associatedPresheaf S F (Over.forget U)).obj Z : Type u) :=
  letI : Module (Γ(Z.unop.left.left, ⊤) : Type u)
      ((associatedPresheaf S F (Over.forget U)).obj Z : Type u) :=
    inferInstanceAs (Module (Γ(Z.unop.left.left, ⊤) : Type u)
      (Γ((Scheme.Modules.pullback Z.unop.left.hom).obj F, ⊤) : Type u))
  Module.compHom _ Z.unop.hom.left.appTop.hom

omit [F.IsQuasicoherent] in
/-- On the objects over `U` the restriction maps of `Fᵃ` are `Γ(U, 𝒪)`-linear. -/
theorem sliceAssociatedPresheaf_map_smul {Z W : (Over U)ᵒᵖ} (f : Z ⟶ W)
    (r : (Γ(U.left, ⊤) : Type u))
    (m : ((associatedPresheaf S F (Over.forget U)).obj Z : Type u)) :
    letI := sliceAssociatedPresheafModule F U Z
    letI := sliceAssociatedPresheafModule F U W
    (associatedPresheaf S F (Over.forget U)).map f (r • m) =
      r • (associatedPresheaf S F (Over.forget U)).map f m := by
  have hw : f.unop.left.left ≫ Z.unop.hom.left = W.unop.hom.left :=
    congrArg CategoryTheory.Over.Hom.left (Over.w f.unop)
  have hr : f.unop.left.left.appTop (Z.unop.hom.left.appTop r) = W.unop.hom.left.appTop r :=
    congrArg (fun g ↦ g.appTop r) hw
  exact Eq.trans (pullbackSectionsMap_smul F f.unop.left (Z.unop.hom.left.appTop r) m)
    (congrArg (fun s ↦ s • pullbackSectionsMap F f.unop.left m) hr)

/-- The `Γ(U, 𝒪)`-module of sections of `Fᵃ` over an object over `U`. -/
def sliceAssociatedModuleCatObj (Z : (Over U)ᵒᵖ) :
    ModuleCat.{u} (Γ(U.left, ⊤) : Type u) :=
  letI := sliceAssociatedPresheafModule F U Z
  ModuleCat.of _ ((associatedPresheaf S F (Over.forget U)).obj Z : Type u)

/-- The presheaf `Fᵃ` on the objects over `U`, as a presheaf of `Γ(U, 𝒪)`-modules. -/
def sliceAssociatedModuleCat :
    (Over U)ᵒᵖ ⥤ ModuleCat.{u} (Γ(U.left, ⊤) : Type u) where
  obj Z := sliceAssociatedModuleCatObj F U Z
  map f := ModuleCat.homMk ((associatedPresheaf S F (Over.forget U)).map f)
    fun r ↦ AddCommGrpCat.ext fun m ↦
      (sliceAssociatedPresheaf_map_smul F U f r m).symm
  map_id Z := ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    congrArg (fun g ↦ (AddCommGrpCat.Hom.hom g) m)
      ((associatedPresheaf S F (Over.forget U)).map_id Z)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    congrArg (fun h ↦ (AddCommGrpCat.Hom.hom h) m)
      ((associatedPresheaf S F (Over.forget U)).map_comp f g)

/-- The underlying presheaf of abelian groups of `sliceAssociatedModuleCat F U` is the restriction
of `Fᵃ` to the objects over `U`. -/
def sliceAssociatedModuleCatForget₂Iso :
    (Over.forget U).op ⋙ quasiCoherentPresheafFunctor S F ≅
      sliceAssociatedModuleCat F U ⋙
        forget₂ (ModuleCat.{u} (Γ(U.left, ⊤) : Type u)) AddCommGrpCat.{u} :=
  Iso.refl _

end DCAG.Sites
