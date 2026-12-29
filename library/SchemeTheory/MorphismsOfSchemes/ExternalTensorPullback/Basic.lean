/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ExternalTensorPullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.ConstructionsOfSchemes.SegreProdIso.Main
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible

/-!
# Pullback of an external tensor product along a pair

Pullback of sheaves of modules along a morphism of schemes commutes with the tensor product sheaf
`DCAG.SheafOfModules.Tensor.sheafTensor`. Consequently, for `p : P ⟶ S`, `q : Q ⟶ S` and
morphisms `j : X ⟶ P`, `j' : X ⟶ Q` agreeing over `S`, the pullback of
`AlgebraicGeometry.externalTensorProduct p q F G` along `pullback.lift j j' h` is
`j ^* F ⊗ j' ^* G`. Applied to a Segre embedding with its twist, this gives an immersion into
projective space whose pullback of the hyperplane sheaf is the tensor product of two pullbacks.

## Main definitions

* `DCAG.ExternalTensorPullback.schemePullbackTensorIso`: `g ^* (A ⊗ B) ≅ g ^* A ⊗ g ^* B` for a
  morphism of schemes `g`.
* `DCAG.ExternalTensorPullback.pullbackLift_externalTensorProductIso`: the pullback of
  `AlgebraicGeometry.externalTensorProduct p q F G` along `pullback.lift j j' h` is
  `j ^* F ⊗ j' ^* G`.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AmpleProjectiveImmersion

namespace DCAG.ExternalTensorPullback

universe u

/-! ### Pullback and the tensor product sheaf -/

/-- Pullback of sheaves of modules along a morphism of schemes `g` commutes with the tensor
product sheaf: `g ^* (A ⊗_{𝒪_Y} B) ≅ g ^* A ⊗_{𝒪_X} g ^* B`, by the canonical comparison
`DCAG.RingedSpace.comparison`. -/
def schemePullbackTensorIso {X Y : Scheme.{u}} (g : X ⟶ Y) (A B : Y.Modules) :
    (Scheme.Modules.pullback g).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (A)).obj (B))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.pullback g).obj A))).obj (((Scheme.Modules.pullback g).obj B))) :=
  @asIso _ _ _ _ (DCAG.RingedSpace.comparison g.toLRSHom.toShHom A B)
    (DCAG.PullbackTensorIso.isIso_comparison g.toLRSHom.toShHom A B)

/-- Functoriality of the tensor product sheaf in both arguments, as an isomorphism. -/
def tensorSheafMapIso {X : Scheme.{u}} {A A' B B' : X.Modules} (eA : A ≅ A') (eB : B ≅ B') :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (A)).obj (B)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (A')).obj (B')) :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).mapIso eA).app B ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj A').mapIso eB

/-- Pseudofunctoriality of the module pullback with the composite named by an equation:
`g ^* (h ^* M) ≅ k ^* M` whenever `g ≫ h = k`. -/
def pullbackCompCongrIso {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) {k : X ⟶ Z}
    (hk : g ≫ h = k) (M : Z.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj M) ≅
      (Scheme.Modules.pullback k).obj M :=
  (Scheme.Modules.pullbackComp g h).app M ≪≫ (Scheme.Modules.pullbackCongr hk).app M

/-! ### Pullback of an external tensor product -/

/-- **The pullback of an external tensor product along a pair.** For `p : P ⟶ S`, `q : Q ⟶ S` and
morphisms `j : X ⟶ P`, `j' : X ⟶ Q` agreeing over `S`, the pullback of
`AlgebraicGeometry.externalTensorProduct p q F G` along the induced morphism
`X ⟶ P ×_S Q` is `j ^* F ⊗ j' ^* G`. -/
def pullbackLift_externalTensorProductIso {X S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (j : X ⟶ P) (j' : X ⟶ Q) (hcomm : j ≫ p = j' ≫ q) (F : P.Modules) (G : Q.Modules) :
    (Scheme.Modules.pullback (pullback.lift j j' hcomm)).obj (externalTensorProduct p q F G) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.pullback j).obj F))).obj (((Scheme.Modules.pullback j').obj G))) :=
  schemePullbackTensorIso (pullback.lift j j' hcomm) _ _ ≪≫
    tensorSheafMapIso
      (pullbackCompCongrIso (pullback.lift j j' hcomm) (pullback.fst p q)
        (pullback.lift_fst j j' hcomm) F)
      (pullbackCompCongrIso (pullback.lift j j' hcomm) (pullback.snd p q)
        (pullback.lift_snd j j' hcomm) G)

end DCAG.ExternalTensorPullback

end
