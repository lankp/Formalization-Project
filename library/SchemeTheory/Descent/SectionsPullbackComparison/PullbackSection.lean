/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SectionsPullbackComparison/PullbackSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# The pullback of sections

## Main definitions

* `AlgebraicGeometry.pullbackSectionHom`: the homomorphism `Γ(F, U) ⟶ Γ(f^* F, V)` for `V ≤ f⁻¹ U`.

## Main results

* `AlgebraicGeometry.pullbackSectionHom_smul`: it is semilinear.
* `AlgebraicGeometry.pullbackSectionHom_map`: it is compatible with restriction.
* `AlgebraicGeometry.pullbackSectionsMap_pullbackSectionHom`: the restriction maps of the presheaf
  `T ↦ Γ(T, F_T)` on the schemes over `S` map pullbacks of sections of `F` to pullbacks.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The pullback of sections `Γ(F, U) ⟶ Γ(f^* F, V)` for a morphism `f : Y ⟶ X` and open subsets
with `V ≤ f⁻¹ U`. -/
noncomputable def pullbackSectionHom {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    Γ(M, U) ⟶ Γ((Scheme.Modules.pullback f).obj M, V) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U ≫
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op

/-- The value of `pullbackSectionHom` is `Scheme.Modules.pullbackSection`. -/
@[simp]
theorem pullbackSectionHom_apply {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (a : M.val.obj (op U)) :
    pullbackSectionHom f M U V h a = Scheme.Modules.pullbackSection f M U V h a := rfl

/-- The pullback of sections is semilinear over the pullback of functions. -/
theorem pullbackSectionHom_smul {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (r : Γ(X, U)) (a : Γ(M, U)) :
    pullbackSectionHom f M U V h (r • a) =
      f.appLE U V h r • pullbackSectionHom f M U V h a := by
  set N := (Scheme.Modules.pullback f).obj M with hN
  set y : Γ(N, f ⁻¹ᵁ U) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U a with hy
  have h2 : (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U (r • a) :
      Γ(N, f ⁻¹ᵁ U)) = f.app U r • y :=
    Scheme.Modules.Hom.app_smul _ r a
  have h1 : pullbackSectionHom f M U V h (r • a) =
      N.presheaf.map (homOfLE h).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U (r • a) :
          Γ(N, f ⁻¹ᵁ U)) := rfl
  have h1' : pullbackSectionHom f M U V h a = N.presheaf.map (homOfLE h).op y := rfl
  rw [h1, h2, h1']
  exact Scheme.Modules.map_smul ..

/-- The pullback of the restriction of a section to a smaller open subset is the pullback of the
section. -/
theorem pullbackSectionHom_map {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (U U' : X.Opens) (hUU' : U' ≤ U) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U') (h' : V ≤ f ⁻¹ᵁ U)
    (a : M.val.obj (op U)) :
    pullbackSectionHom f M U' V h (M.val.map (homOfLE hUU').op a) =
      pullbackSectionHom f M U V h' a := by
  have hnat := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val (homOfLE hUU').op a
  dsimp only [Functor.id_obj] at hnat
  change Scheme.Modules.pullbackSection f M U' V h _ =
    Scheme.Modules.pullbackSection f M U V h' a
  unfold Scheme.Modules.pullbackSection
  rw [hnat]
  change ConcreteCategory.hom (((Scheme.Modules.pullback f).obj M).val.map (homOfLE h).op)
      (ConcreteCategory.hom (((Scheme.Modules.pullback f).obj M).val.map
        ((Opens.map f.base).map (homOfLE hUU')).op) _) = _
  exact (PresheafOfModules.map_comp_apply (((Scheme.Modules.pullback f).obj M).val)
    ((Opens.map f.base).map (homOfLE hUU')).op (homOfLE h).op _).symm.trans
    (PresheafOfModules.congr_map_apply _ (Subsingleton.elim _ _) _)

/-- For a morphism `g : X ⟶ Y` over `S`, the restriction map `Γ(Y, F_Y) → Γ(X, F_X)` is the pullback
of sections along `g` followed by the isomorphism of the pullbacks of `F`. -/
theorem pullbackSectionsMap_eq_comp {S : Scheme.{u}} (F : S.Modules) {X Y : Over S}
    (g : X ⟶ Y) (h' : (⊤ : X.left.Opens) ≤ g.left ⁻¹ᵁ (⊤ : Y.left.Opens))
    (s : Γ((Scheme.Modules.pullback Y.hom).obj F, ⊤)) :
    pullbackSectionsMap F g s =
      ((Scheme.Modules.pullbackCongr (Over.w g)).hom.app F).val.app (op ⊤)
        (((Scheme.Modules.pullbackComp g.left Y.hom).hom.app F).val.app (op ⊤)
          (Scheme.Modules.pullbackSection g.left ((Scheme.Modules.pullback Y.hom).obj F) ⊤ ⊤
            h' s)) := by
  set aM : (Scheme.Modules.pullback g.left).obj ((Scheme.Modules.pullback Y.hom).obj F) ⟶
      (Scheme.Modules.pullback X.hom).obj F :=
    (Scheme.Modules.pullbackComp g.left Y.hom).hom.app F ≫
      (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F with haM
  have hr : ((Scheme.Modules.pullbackCongr (Over.w g)).hom.app F).val.app (op ⊤)
        (((Scheme.Modules.pullbackComp g.left Y.hom).hom.app F).val.app (op ⊤)
          (Scheme.Modules.pullbackSection g.left ((Scheme.Modules.pullback Y.hom).obj F) ⊤ ⊤
            h' s)) =
      aM.val.app (op ⊤)
        (Scheme.Modules.pullbackSection g.left ((Scheme.Modules.pullback Y.hom).obj F) ⊤ ⊤
          h' s) := rfl
  rw [hr]
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply aM.val (homOfLE h').op
    ((((Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app
      ((Scheme.Modules.pullback Y.hom).obj F)).val.app (op ⊤)) s)).symm
  exact PresheafOfModules.congr_map_apply _ (Subsingleton.elim _ _) _

/-- Let `W` be an open subset of `S` whose preimages in `X` and `Y` are everything. For a morphism
`X ⟶ Y` over `S`, the restriction map maps the pullback to `Y` of a section of `F` over `W` to its
pullback to `X`. -/
theorem pullbackSectionsMap_pullbackSectionHom {S : Scheme.{u}} (F : S.Modules)
    {X Y : Over S} (g : X ⟶ Y) (W : S.Opens) (hY : (⊤ : Y.left.Opens) ≤ Y.hom ⁻¹ᵁ W)
    (hX : (⊤ : X.left.Opens) ≤ X.hom ⁻¹ᵁ W) (c : F.val.obj (op W)) :
    pullbackSectionsMap F g (pullbackSectionHom Y.hom F W ⊤ hY c) =
      pullbackSectionHom X.hom F W ⊤ hX c := by
  have h' : (⊤ : X.left.Opens) ≤ g.left ⁻¹ᵁ (⊤ : Y.left.Opens) := by simp
  have hcomp : (⊤ : X.left.Opens) ≤ (g.left ≫ Y.hom) ⁻¹ᵁ W := by
    rw [Over.w g]; exact hX
  have e2 := Scheme.Modules.pullbackSection_comp g.left Y.hom F W ⊤ ⊤ hY h' hcomp c
  have e3 := Scheme.Modules.pullbackSection_congr (Over.w g) F W ⊤ hcomp hX c
  rw [pullbackSectionsMap_eq_comp F g h' (pullbackSectionHom Y.hom F W ⊤ hY c)]
  exact (congrArg (fun z ↦ ConcreteCategory.hom
    (((Scheme.Modules.pullbackCongr (Over.w g)).hom.app F).val.app (op ⊤)) z) e2).trans e3

end AlgebraicGeometry
