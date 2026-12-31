/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SheavesOfModules.Quasicoherent

/-!
# Isomorphisms and inverse images of sheaves of modules on a scheme

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_stalk`,
  `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict`: a morphism of sheaves of modules is an
  isomorphism if it is one on every stalk, or on every member of an open covering.
* `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_moduleSpecΓ`: on an affine scheme, a morphism of
  quasi-coherent modules is an isomorphism if it is one on global sections.
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback`: the inverse image of a quasi-coherent
  module is quasi-coherent.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-! ### Invertibility is local -/

/-- A morphism of sheaves of modules on a scheme that is an isomorphism on every stalk is an
isomorphism. -/
theorem isIso_of_isIso_stalk {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map φ.mapPresheaf)) :
    IsIso φ := by
  rw [← isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf X)]
  let ψ : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} X.toTopCat) ⟶
      ⟨N.presheaf, N.isSheaf⟩ := ⟨φ.mapPresheaf⟩
  have := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ψ
  exact (TopCat.Sheaf.forget Ab.{u} X.toTopCat).map_isIso ψ

/-- Let a natural transformation from `F` to `G` be an isomorphism at `X` and `Y`.  If `F.map φ` is
an isomorphism, then so is `G.map φ`. -/
private theorem isIso_map_of_isIso_app {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (α : F ⟶ G) {X Y : C} (φ : X ⟶ Y) [IsIso (α.app X)] [IsIso (α.app Y)] [IsIso (F.map φ)] :
    IsIso (G.map φ) := by
  have : IsIso (α.app X ≫ G.map φ) := by
    rw [← α.naturality φ]
    infer_instance
  exact IsIso.of_isIso_comp_left (α.app X) _

/-- A morphism of sheaves of modules on a scheme is an isomorphism if its restriction to every
member of an open covering is one. -/
theorem isIso_of_isIso_restrict {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {I : Type*} (U : I → X.Opens) (hU : IsOpenCover U)
    (h : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map φ)) : IsIso φ := by
  have key : ∀ (i : I) (y : (U i).toScheme), IsIso ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} ((U i).ι y)).map φ) := by
    intro i y
    have : IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map φ) := h i
    have h3 : IsIso ((Scheme.Modules.restrictFunctor (U i).ι ⋙ Scheme.Modules.toPresheaf _ ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} y).map φ) :=
      Functor.map_isIso (Scheme.Modules.toPresheaf _ ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} y) _
    exact isIso_map_of_isIso_app (Scheme.Modules.restrictStalkNatIso (U i).ι y).hom φ
  refine isIso_of_isIso_stalk φ fun x ↦ ?_
  obtain ⟨i, hi⟩ := hU.exists_mem x
  exact key i ⟨x, hi⟩

/-! ### The affine criterion -/

/-- On an affine scheme, a morphism of quasi-coherent modules that is an isomorphism on global
sections is an isomorphism. -/
theorem isIso_of_isIso_moduleSpecΓ {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (h : IsIso (moduleSpecΓFunctor.map φ)) : IsIso φ := by
  have : IsIso (Scheme.Modules.fromTildeΓNatTrans.app M) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ M).mp ‹_›
  have : IsIso (Scheme.Modules.fromTildeΓNatTrans.app N) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ N).mp ‹_›
  have : IsIso ((moduleSpecΓFunctor (R := R) ⋙ tilde.functor R).map φ) :=
    Functor.map_isIso (tilde.functor R) _
  exact isIso_map_of_isIso_app (G := 𝟭 _) Scheme.Modules.fromTildeΓNatTrans φ

/-! ### Inverse images -/

/-- The inverse image of a quasi-coherent module along a morphism of schemes is quasi-coherent
([Stacks Project, Tag 01BG]). -/
@[stacks 01LA "the section's item (7): the pullback of a quasi-coherent module along a morphism of
schemes is quasi-coherent"]
instance isQuasicoherent_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    [F.IsQuasicoherent] : ((Scheme.Modules.pullback f).obj F).IsQuasicoherent :=
  have : SheafOfModules.IsQuasicoherent (R :=
      _root_.structureSheafRing Y.toLocallyRingedSpace.toSheafedSpace) F :=
    ‹_›
  AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent f.toLRSHom.toShHom F

end AlgebraicGeometry.Scheme.Modules

end
