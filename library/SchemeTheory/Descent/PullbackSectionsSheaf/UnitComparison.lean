/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/PullbackSectionsSheaf/UnitComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Global sections of a module on a scheme as morphisms from the structure sheaf

A global section of a module `M` on a scheme `X` is a morphism `𝒪_X ⟶ M`. For a morphism `f : X ⟶ Y`
of schemes `f^* 𝒪_Y` is `𝒪_X`, so a global section of a module on `Y` has a pullback to `X`.

## Main definitions

* `AlgebraicGeometry.Scheme.unitModule`: the structure sheaf as a module over itself.
* `AlgebraicGeometry.Scheme.Modules.sectionsTopEquiv`: `Γ(M, ⊤)` is `SheafOfModules.sections`.
* `AlgebraicGeometry.Scheme.Modules.unitHomEquivTop`: `Γ(M, ⊤)` is the type of morphisms `𝒪_X ⟶ M`.
* `AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit`: the morphism `𝒪_Y ⟶ f_* 𝒪_X`.
* `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso`: the isomorphism `f^* 𝒪_Y ≅ 𝒪_X`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_comp`: `pullbackUnitIso` is compatible with
  composition.
* `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_sections_naturality`: the morphism of a global
  section is compatible with pullback.

## Implementation notes

`Scheme.unitModule`, `Scheme.Modules.unitToPushforwardUnit` and `Scheme.Modules.unitHomEquivTop` are
Mathlib's objects for `SheafOfModules`, with types in `X.Modules`; `rw` and `simp` do not unfold one
type to the other.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The structure sheaf of a scheme as a module over itself. -/
noncomputable def Scheme.unitModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

instance (X : Scheme.{u}) : (Scheme.unitModule X).IsQuasicoherent :=
  inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent

/-- Restriction maps of a module on a scheme compose. -/
lemma Scheme.Modules.presheaf_map_comp_apply {X : Scheme.{u}} (M : X.Modules)
    {U V W : X.Opensᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (x : M.presheaf.obj U) :
    M.presheaf.map j (M.presheaf.map i x) = M.presheaf.map (i ≫ j) x := by
  rw [M.presheaf.map_comp]; rfl

/-- A morphism of modules on a scheme commutes with the restriction maps. -/
lemma Scheme.Modules.Hom.app_presheaf_map {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {U V : X.Opens} (i : U ⟶ V) (x : Γ(M, V)) :
    φ.app U (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app V x) := by
  have h := φ.mapPresheaf.naturality i.op
  exact congr($h x)

/-- The global sections of a module on a scheme are the sections of its sheaf, since `⊤` is a
terminal object of the opens. -/
noncomputable def Scheme.Modules.sectionsTopEquiv {X : Scheme.{u}} (M : X.Modules) :
    Γ(M, ⊤) ≃ M.sections :=
  (DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal M
    (isTerminalTop (α := X.Opens))).symm

/-- The value on `U` of the section `sectionsTopEquiv M x` is the restriction of `x` to `U`. -/
lemma Scheme.Modules.sectionsTopEquiv_val {X : Scheme.{u}} (M : X.Modules) (x : Γ(M, ⊤))
    (U : X.Opensᵒᵖ) :
    (Scheme.Modules.sectionsTopEquiv M x).val U =
      M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op x := by
  have h : isTerminalTop.from U.unop = homOfLE (le_top : U.unop ≤ ⊤) := Subsingleton.elim _ _
  exact PresheafOfModules.congr_map_apply M.val (congrArg Quiver.Hom.op h) x

/-- The value on `U` of the pushforward of a section along `f` is its value on `f ⁻¹ᵁ U`. -/
lemma Scheme.Modules.pushforwardSections_val {X Y : Scheme.{u}} (f : X ⟶ Y) (N : X.Modules)
    (s : N.sections) (U : Y.Opensᵒᵖ) :
    (SheafOfModules.pushforwardSections f.toRingCatSheafHom s).val U =
      s.val (op (f ⁻¹ᵁ U.unop)) := rfl

/-- The value on `U` of the image of a section under `α` is the image of its value on `U`. -/
lemma Scheme.Modules.sectionsMap_val {X : Scheme.{u}} {M N : X.Modules} (α : M ⟶ N)
    (s : M.sections) (U : X.Opensᵒᵖ) :
    (SheafOfModules.sectionsMap α s).val U = α.app U.unop (s.val U) := rfl

/-- The global sections of a module `M` on a scheme `X` are the morphisms `𝒪_X ⟶ M`. -/
noncomputable def Scheme.Modules.unitHomEquivTop {X : Scheme.{u}} (M : X.Modules) :
    Γ(M, ⊤) ≃ (Scheme.unitModule X ⟶ M) :=
  (Scheme.Modules.sectionsTopEquiv M).trans (SheafOfModules.unitHomEquiv M).symm

/-- The section of the morphism `unitHomEquivTop M x` is `sectionsTopEquiv M x`. -/
lemma Scheme.Modules.unitHomEquiv_unitHomEquivTop {X : Scheme.{u}} (M : X.Modules)
    (x : Γ(M, ⊤)) :
    SheafOfModules.unitHomEquiv M (Scheme.Modules.unitHomEquivTop M x) =
      Scheme.Modules.sectionsTopEquiv M x :=
  (SheafOfModules.unitHomEquiv M).apply_symm_apply _

/-- The morphism `𝒪_Y ⟶ f_* 𝒪_X` of a morphism of schemes `f : X ⟶ Y`. -/
noncomputable def Scheme.Modules.unitToPushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.unitModule Y ⟶ (Scheme.Modules.pushforward f).obj (Scheme.unitModule X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

/-- The morphisms `unitToPushforwardUnit` are compatible with composition of morphisms of
schemes. -/
lemma Scheme.Modules.unitToPushforwardUnit_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Scheme.Modules.unitToPushforwardUnit g ≫
        (Scheme.Modules.pushforward g).map (Scheme.Modules.unitToPushforwardUnit f) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app (Scheme.unitModule X) =
      Scheme.Modules.unitToPushforwardUnit (f ≫ g) := by
  ext U
  rfl

/-- The isomorphism `f^* 𝒪_Y ≅ 𝒪_X` for a morphism of schemes `f : X ⟶ Y`. -/
noncomputable def Scheme.Modules.pullbackUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (Scheme.unitModule Y) ≅ Scheme.unitModule X :=
  have : (TopologicalSpace.Opens.map f.base).Final :=
    CategoryTheory.final_of_representablyFlat _
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  have hiso : IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom
  @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) hiso

/-- The morphism adjoint to `pullbackUnitIso f` is `unitToPushforwardUnit f`. -/
lemma Scheme.Modules.pullbackUnitIso_homEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (Scheme.Modules.pullbackUnitIso f).hom =
      Scheme.Modules.unitToPushforwardUnit f := by
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

/-- `pullbackUnitIso` is compatible with composition of morphisms of schemes. -/
lemma Scheme.Modules.pullbackUnitIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).inv.app (Scheme.unitModule Z) ≫
      (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackUnitIso g).hom ≫
      (Scheme.Modules.pullbackUnitIso f).hom =
      (Scheme.Modules.pullbackUnitIso (f ≫ g)).hom := by
  have hu : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (Scheme.unitModule Y) ≫
        (Scheme.Modules.pushforward f).map (Scheme.Modules.pullbackUnitIso f).hom =
      Scheme.Modules.unitToPushforwardUnit f := fun f ↦
    Scheme.Modules.pullbackUnitIso_homEquiv f
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [Scheme.Modules.pullbackUnitIso_homEquiv]
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  rw [pullbackComp_unit]
  simp only [Category.assoc]
  rw [← (Scheme.Modules.pushforwardComp f g).hom.naturality_assoc,
    ← (Scheme.Modules.pushforwardComp f g).hom.naturality]
  simp only [Functor.comp_map]
  simp only [← Functor.map_comp_assoc]
  have hn : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _ ≫
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map
          (Scheme.Modules.pullbackUnitIso g).hom) =
      (Scheme.Modules.pullbackUnitIso g).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (Scheme.unitModule Y) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality _).symm
  rw [reassoc_of% hn, hu f]
  rw [Functor.map_comp]
  simp only [← Category.assoc]
  rw [hu g]
  simp only [Category.assoc]
  exact Scheme.Modules.unitToPushforwardUnit_comp f g

/-- `pullbackUnitIso_comp` for a composite `h` with `f ≫ g = h`. -/
lemma Scheme.Modules.pullbackUnitIso_comp_eq {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) :
    (Scheme.Modules.pullbackCongr w).inv.app (Scheme.unitModule Z) ≫
      (Scheme.Modules.pullbackComp f g).inv.app (Scheme.unitModule Z) ≫
      (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackUnitIso g).hom ≫
      (Scheme.Modules.pullbackUnitIso f).hom =
      (Scheme.Modules.pullbackUnitIso h).hom := by
  subst h
  simpa [Scheme.Modules.pullbackCongr, NatTrans.id_app] using
    Scheme.Modules.pullbackUnitIso_comp f g

/-- For `α : M ⟶ f_* N` and a global section `x` of `M`, the section of `N` given by `α x`, pushed
forward, is the image under `α` of the section given by `x`. -/
private lemma pushforwardSections_sectionsTopEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules)
    (α : M ⟶ (Scheme.Modules.pushforward f).obj N) (x : Γ(M, ⊤)) :
    SheafOfModules.pushforwardSections f.toRingCatSheafHom
        (Scheme.Modules.sectionsTopEquiv N
          (N.presheaf.map (eqToHom (show ⊤ = f ⁻¹ᵁ ⊤ by simp)).op (α.app ⊤ x))) =
      SheafOfModules.sectionsMap α (Scheme.Modules.sectionsTopEquiv M x) := by
  ext Z
  rw [Scheme.Modules.pushforwardSections_val, Scheme.Modules.sectionsTopEquiv_val,
    Scheme.Modules.sectionsMap_val, Scheme.Modules.sectionsTopEquiv_val,
    Scheme.Modules.Hom.app_presheaf_map, Scheme.Modules.pushforward_obj_presheaf_map]
  exact (Scheme.Modules.presheaf_map_comp_apply N _ _ _).trans
    (congrArg (fun k ↦ N.presheaf.map k (α.app ⊤ x)) (Subsingleton.elim _ _))

/-- Let `k : f^* M ⟶ N` for a morphism `f : X ⟶ Y`, and `x` a global section of `M`. The morphism
`𝒪_X ⟶ N` of the image of `x` in `N` is the pullback of the morphism `𝒪_Y ⟶ M` of `x`, followed by
`k`. -/
lemma Scheme.Modules.pullbackUnitIso_sections_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules)
    (k : (Scheme.Modules.pullback f).obj M ⟶ N) (x : Γ(M, ⊤)) :
    (Scheme.Modules.pullbackUnitIso f).hom ≫
        Scheme.Modules.unitHomEquivTop N
          (N.presheaf.map (eqToHom (show ⊤ = f ⁻¹ᵁ ⊤ by simp)).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N k).app ⊤ x)) =
      (Scheme.Modules.pullback f).map (Scheme.Modules.unitHomEquivTop M x) ≫ k := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Scheme.Modules.pullbackUnitIso_homEquiv,
    Adjunction.homEquiv_naturality_left]
  apply (SheafOfModules.unitHomEquiv _).injective
  exact (SheafOfModules.pushforwardSections_unitHomEquiv f.toRingCatSheafHom
      (Scheme.Modules.unitHomEquivTop N _)).symm.trans
    ((((congrArg (SheafOfModules.pushforwardSections f.toRingCatSheafHom)
            (Scheme.Modules.unitHomEquiv_unitHomEquivTop N _)).trans
          (pushforwardSections_sectionsTopEquiv f M N _ x)).trans
        (congrArg (SheafOfModules.sectionsMap _)
          (Scheme.Modules.unitHomEquiv_unitHomEquivTop M x)).symm).trans
      (SheafOfModules.unitHomEquiv_comp_apply _ _).symm)

end AlgebraicGeometry
