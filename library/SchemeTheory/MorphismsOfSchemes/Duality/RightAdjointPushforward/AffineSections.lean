/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.HomSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# The restriction of a module to an affine open

Let `f : Y ⟶ X` be an affine morphism of schemes. Restriction of scalars from modules over `f_* 𝒪_Y`
to modules over `𝒪_X` has a right adjoint, the functor `ℰom_{𝒪_X}(f_* 𝒪_Y, -)`. Its sections are
computed on the affine opens of `X`.

## Main definitions

* `AlgebraicGeometry.moduleSpecSectionsIso`: the global sections of the restriction of a module to
  `Spec Γ(X, V)` are its sections over the affine open `V`.

## References

* [Stacks Project, Tag 0BUZ](https://stacks.math.columbia.edu/tag/0BUZ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace CategoryTheory

/-- A fully faithful additive functor induces an additive equivalence on hom-groups. -/
public noncomputable def ffAddEquiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] {F : C ⥤ D} (hF : F.FullyFaithful)
    [F.Additive] (X Y : C) : AddEquiv (X ⟶ Y) (F.obj X ⟶ F.obj Y) where
  toFun := hF.homEquiv
  invFun := hF.homEquiv.symm
  left_inv := hF.homEquiv.left_inv
  right_inv := hF.homEquiv.right_inv
  map_add' := by
    intro f g
    change F.map (f + g) = F.map f + F.map g
    simp

/-- Transporting hom-groups along isomorphisms of source and target is additive. -/
public noncomputable def isoAddEquiv {C : Type*} [Category C] [Preadditive C]
    {X Y X' Y' : C} (i : X ≅ X') (j : Y ≅ Y') : AddEquiv (X ⟶ Y) (X' ⟶ Y') where
  toFun := i.homCongr j
  invFun := (i.homCongr j).symm
  left_inv := (i.homCongr j).left_inv
  right_inv := (i.homCongr j).right_inv
  map_add' := by intro f g; simp [Iso.homCongr]

end CategoryTheory

namespace AlgebraicGeometry

add_to_stacks 0BUZ "the adjunction" RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction

/-- The module of global sections of the restriction of `F` to `Spec Γ(X, V)`, as an object of
`ModuleCat Γ(X, V)`, is the module of sections of `F` over the affine open `V`. -/
public noncomputable def moduleSpecSectionsIso {X : Scheme.{u}} (F : X.Modules)
    (V : X.affineOpens) [IsOpenImmersion V.2.fromSpec] :
    (AlgebraicGeometry.moduleSpecΓFunctor
      (R := CommRingCat.of Γ(X, V.1))).obj
        ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj F) ≅
      ModuleCat.of Γ(X, V.1) Γ(F, V.1) := by
  have hTop : V.2.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V.1)).Opens) = V.1 :=
    (Scheme.Hom.image_top_eq_opensRange _).trans V.2.opensRange_fromSpec
  let e : Γ(F.restrict V.2.fromSpec, ⊤) ≃ₗ[Γ(X, V.1)] Γ(F, V.1) :=
    (restrictSectionsEquiv F V.2 ⊤).trans
      (sectionsCongrSelf F hTop (fromSpec_image_le V.2 ⊤))
  exact e.toModuleIso

/-- The explicit coextension-of-scalars sections over `U` are the morphisms, over `U`, from the
pushforward of the structure sheaf of `Y` to `F`. -/
public noncomputable def coextSecToHom
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) (U : X.Opens) :
    DCAG.PresheafOfModules.CoextendScalars.coextSec f.toRingCatSheafHom.hom F.val (op U) ≃+
      ((Scheme.Modules.restrictFunctor U.ι).obj
        ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)) ⟶
       (Scheme.Modules.restrictFunctor U.ι).obj F) := by
  let G := SheafOfModules.overFunctor X.ringCatSheaf U
  let E := Scheme.Modules.overEquiv U
  let M : X.Modules := (Scheme.Modules.pushforward f).obj
    (SheafOfModules.unit Y.ringCatSheaf)
  let S := G.obj M
  let T := G.obj F
  let hForget := SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over U)
  letI : E.functor.Additive := { map_add := by intro A B x y; ext; rfl }
  let h₁ : AddEquiv (DCAG.PresheafOfModules.CoextendScalars.coextSec f.toRingCatSheafHom.hom F.val
    (op U)) (S ⟶ T) := by
    change AddEquiv (S.val ⟶ T.val) (S ⟶ T)
    exact (ffAddEquiv hForget S T).symm
  let h₂ : AddEquiv (S ⟶ T) (E.functor.obj S ⟶ E.functor.obj T) :=
    ffAddEquiv E.fullyFaithfulFunctor S T
  let eS := (Scheme.Modules.overFunctorEquiv U).app M
  change E.functor.obj S ≅ (Scheme.Modules.restrictFunctor U.ι).obj M at eS
  let eT := (Scheme.Modules.overFunctorEquiv U).app F
  change E.functor.obj T ≅ (Scheme.Modules.restrictFunctor U.ι).obj F at eT
  exact h₁.trans (h₂.trans (isoAddEquiv eS eT))

end AlgebraicGeometry
