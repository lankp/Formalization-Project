/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.Categories.Adjunction.UniqueComp

/-!
# Coherence of the direct image and the pullback of modules

## Main definitions

* `AlgebraicGeometry.Space.ModulePushforwardCoherence`: Isomorphisms `(𝟙 X)_* ≅ 𝟭` that are
  compatible with the associative isomorphisms `g_* f_* ≅ (f ≫ g)_*`.
* `AlgebraicGeometry.Space.ModulePushforwardCoherence.modulePullbackIdIso`: the isomorphism `(𝟙 X)^*
  ≅ 𝟭`.
* `AlgebraicGeometry.Space.modulePullbackTriangle`: the isomorphism `k^* ≅ f^* g^*` for `f ≫ g = k`.
* `AlgebraicGeometry.Space.ModulePushforwardCoherence.modulePullbackEquivalence`: the pullback of
  modules along an isomorphism is an equivalence.

## Main results

* `AlgebraicGeometry.Space.modulePullbackCompIso_eq_leftAdjointCompIso`: the isomorphism `f^* g^* ≅
  (f ≫ g)^*` is that of the left adjoints of `(f ≫ g)_* ≅ g_* f_*`.
* `AlgebraicGeometry.Space.modulePullbackTriangle_eq`: the definition of `modulePullbackTriangle`.
* `AlgebraicGeometry.Space.modulePullbackTriangle_rfl`: for `k = f ≫ g`, `modulePullbackTriangle` is
  the inverse of `modulePullbackCompIso`.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {V W X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism `f^* g^* ≅ (f ≫ g)^*` is that of the left adjoints of `(f ≫ g)_* ≅ g_* f_*`. -/
theorem modulePullbackCompIso_eq_leftAdjointCompIso
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullbackCompIso B S hS f g =
      Adjunction.leftAdjointCompIso (modulePullbackAdjunction B S hS g)
        (modulePullbackAdjunction B S hS f) (modulePullbackAdjunction B S hS (f ≫ g))
        (modulePushforwardCompIso B S hS f g) :=
  Adjunction.leftAdjointUniq_ofNatIsoRight_comp _ _ _ _

/-- Isomorphisms `(𝟙 X)_* ≅ 𝟭` that are compatible with the associative isomorphisms `g_* f_* ≅ (f ≫
g)_*`. -/
structure ModulePushforwardCoherence (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) where
  /-- The direct image along an identity is the identity functor. -/
  idIso : ∀ X : AlgebraicSpaces B S hS,
    modulePushforward B S hS (𝟙 X) ≅ 𝟭 (Modules.{u, u} B S hS X.1 X.2)
  /-- The associativity coherence: for three composable morphisms the two ways of comparing
  `f_* ∘ g_* ∘ h_*` with `(f ≫ g ≫ h)_*` agree. -/
  assoc : ∀ {W X Y Z : AlgebraicSpaces B S hS} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
    isoWhiskerLeft (modulePushforward B S hS f) (modulePushforwardCompIso B S hS g h) ≪≫
        modulePushforwardCompIso B S hS f (g ≫ h) =
      (associator (modulePushforward B S hS f) (modulePushforward B S hS g)
          (modulePushforward B S hS h)).symm ≪≫
        isoWhiskerRight (modulePushforwardCompIso B S hS f g)
          (modulePushforward B S hS h) ≪≫
        modulePushforwardCompIso B S hS (f ≫ g) h
  /-- The unit law at the source: the comparison for `𝟙 X ≫ f` is the identity law. -/
  id_comp : ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y),
    modulePushforwardCompIso B S hS (𝟙 X) f =
      isoWhiskerRight (idIso X) (modulePushforward B S hS f) ≪≫
        leftUnitor (modulePushforward B S hS f)
  /-- The unit law at the target: the comparison for `f ≫ 𝟙 Y` is the identity law. -/
  comp_id : ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y),
    modulePushforwardCompIso B S hS f (𝟙 Y) =
      isoWhiskerLeft (modulePushforward B S hS f) (idIso Y) ≪≫
        rightUnitor (modulePushforward B S hS f)

namespace ModulePushforwardCoherence

variable (hc : ModulePushforwardCoherence B S hS)

/-- The isomorphism `(𝟙 X)^* ≅ 𝟭`. -/
def modulePullbackIdIso (X : AlgebraicSpaces B S hS) :
    modulePullback B S hS (𝟙 X) ≅ 𝟭 (Modules.{u, u} B S hS X.1 X.2) :=
  Adjunction.leftAdjointIdIso (modulePullbackAdjunction B S hS (𝟙 X)) (hc.idIso X)

end ModulePushforwardCoherence

/-- The isomorphism `k^* ≅ f^* g^*` for `f ≫ g = k`. -/
def modulePullbackTriangle (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k) :
    modulePullback B S hS k ≅ modulePullback B S hS g ⋙ modulePullback B S hS f :=
  eqToIso (congrArg (modulePullback B S hS) hk.symm) ≪≫
    (modulePullbackCompIso B S hS f g).symm

/-- The definition of `modulePullbackTriangle`. -/
theorem modulePullbackTriangle_eq {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k) :
    modulePullbackTriangle B S hS hk =
      eqToIso (congrArg (modulePullback B S hS) hk.symm) ≪≫
        (modulePullbackCompIso B S hS f g).symm := rfl

/-- For `k = f ≫ g`, `modulePullbackTriangle` is the inverse of `modulePullbackCompIso`. -/
theorem modulePullbackTriangle_rfl (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullbackTriangle B S hS (f := f) (g := g) rfl =
      (modulePullbackCompIso B S hS f g).symm := by
  rw [modulePullbackTriangle_eq]
  simp

namespace ModulePushforwardCoherence

/-- The pullback of modules along an isomorphism is an equivalence. -/
def modulePullbackEquivalence (hc : ModulePushforwardCoherence B S hS) (e : X ≅ Y) :
    Modules.{u, u} B S hS Y.1 Y.2 ≌ Modules.{u, u} B S hS X.1 X.2 :=
  CategoryTheory.Equivalence.mk (modulePullback B S hS e.hom) (modulePullback B S hS e.inv)
    ((hc.modulePullbackIdIso Y).symm ≪≫ modulePullbackTriangle B S hS e.inv_hom_id)
    ((modulePullbackTriangle B S hS e.hom_inv_id).symm ≪≫ hc.modulePullbackIdIso X)

end ModulePushforwardCoherence

end AlgebraicGeometry.Space

end
