/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/DescendsAlong.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.Functor.DescentOfMaps
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.PropertiesOfSchemes.AffinePullbackCentral
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme

/-!
# Descent of quasi-coherent modules of finite presentation

[Stacks, Tag 01ZR] for the categories of quasi-coherent modules: modules of finite presentation on a
limit, morphisms between them and equalities of morphisms come from a stage. The descent of
morphisms holds for every isomorphism of the iterated inverse image with that along the composite.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_pullbackQcoh_iso_of_isLimit`: modules.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_descendsAlong_pullbackQcoh_of_isLimit`: morphisms.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_pullbackQcoh_map_eq_of_isLimit`: equalities.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open _root_.AlgebraicGeometry

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

/-- With an affine limit and an affine stage, a morphism between inverse images to the limit of
quasi-coherent modules of finite presentation comes from a later stage, along every isomorphism of
iterated inverse images. -/
theorem exists_descendsAlong_pullbackQcoh_of_isLimit (hc : IsLimit c) (i : I) [IsAffine c.pt]
    [IsAffine (D.obj i)]
    (M N : (SheafOfModules.isQuasicoherent (D.obj i).ringCatSheaf).FullSubcategory)
    [M.obj.IsFinitePresentation] [N.obj.IsFinitePresentation]
    (φ : (DCAG.Modules.pullbackQcoh (c.π.app i)).obj M ⟶
      (DCAG.Modules.pullbackQcoh (c.π.app i)).obj N) :
    ∃ (j : I) (e : j ⟶ i),
      ∀ κ : DCAG.Modules.pullbackQcoh (D.map e) ⋙ DCAG.Modules.pullbackQcoh (c.π.app j) ≅
          DCAG.Modules.pullbackQcoh (c.π.app i),
        Functor.DescendsAlong κ φ := by
  obtain ⟨j, e, φj, hφj⟩ := exists_map_of_pullback_of_isLimit D c hc i M.obj N.obj φ.hom
  refine ⟨j, e, fun κ ↦ ?_⟩
  let κ₀ : DCAG.Modules.pullbackQcoh (D.map e) ⋙ DCAG.Modules.pullbackQcoh (c.π.app j) ≅
      DCAG.Modules.pullbackQcoh (c.π.app i) :=
    NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _
        ((Scheme.Modules.pullbackComp (c.π.app j) (D.map e) ≪≫
          Scheme.Modules.pullbackCongr (c.w e)).app X.obj))
      (fun f ↦ ObjectProperty.hom_ext _
        ((Scheme.Modules.pullbackComp (c.π.app j) (D.map e) ≪≫
          Scheme.Modules.pullbackCongr (c.w e)).hom.naturality f.hom))
  have h₀ : Functor.DescendsAlong κ₀ φ :=
    ⟨ObjectProperty.homMk φj, ObjectProperty.hom_ext _ hφj⟩
  exact h₀.of_natEndCentral (Functor.NatEndCentral.of_comp_faithful (d := ObjectProperty.ι _)
    (Scheme.Modules.natEndCentral_pullback_of_isAffine (X := c.pt) (Y := D.obj i) (c.π.app i))) κ

/-- A quasi-coherent module of finite presentation on the limit is the inverse image of one on a
stage. -/
theorem exists_pullbackQcoh_iso_of_isLimit (hc : IsLimit c)
    [∀ j : I, CompactSpace (D.obj j)] [∀ j : I, QuasiSeparatedSpace (D.obj j)]
    (N : (SheafOfModules.isQuasicoherent c.pt.ringCatSheaf).FullSubcategory)
    [N.obj.IsFinitePresentation] :
    ∃ (i : I) (M : (SheafOfModules.isQuasicoherent (D.obj i).ringCatSheaf).FullSubcategory),
      M.obj.IsFinitePresentation ∧
        Nonempty ((DCAG.Modules.pullbackQcoh (c.π.app i)).obj M ≅ N) := by
  obtain ⟨i, F, hF, ⟨e⟩⟩ := exists_isFinitePresentation_pullback_iso_of_qcqs D c hc N.obj
  exact ⟨i, ⟨F, DCAG.Modules.isQuasicoherent_of_isFinitePresentation F⟩, hF,
    ⟨ObjectProperty.isoMk _ e.symm⟩⟩

/-- Two morphisms of quasi-coherent modules of finite presentation on a quasi-compact stage with
equal inverse images to the limit have equal inverse images to a later stage. -/
theorem exists_pullbackQcoh_map_eq_of_isLimit (hc : IsLimit c) (i : I)
    [CompactSpace (D.obj i)]
    {M N : (SheafOfModules.isQuasicoherent (D.obj i).ringCatSheaf).FullSubcategory}
    [M.obj.IsFinitePresentation] [N.obj.IsFinitePresentation] (ψ₁ ψ₂ : M ⟶ N)
    (h : (DCAG.Modules.pullbackQcoh (c.π.app i)).map ψ₁ =
      (DCAG.Modules.pullbackQcoh (c.π.app i)).map ψ₂) :
    ∃ (j : I) (e : j ⟶ i), (DCAG.Modules.pullbackQcoh (D.map e)).map ψ₁ =
      (DCAG.Modules.pullbackQcoh (D.map e)).map ψ₂ := by
  obtain ⟨j, e, he⟩ := exists_pullback_map_eq_of_isLimit' D c hc i M.obj N.obj ψ₁.hom ψ₂.hom
    (congrArg (fun f ↦ f.hom) h)
  exact ⟨j, e, ObjectProperty.hom_ext _ he⟩

end DCAG.AlgebraicGeometry.ModuleLimits
