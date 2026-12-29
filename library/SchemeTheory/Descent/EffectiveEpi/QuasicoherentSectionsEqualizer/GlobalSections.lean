/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EffectiveEpi/QuasicoherentSectionsEqualizer/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import SchemeTheory.CohomologyOfSchemes.Variety.EulerChar.BaseChange
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk

/-!
# The quasi-coherent sections equalizer condition and global sections of pullbacks

This file defines `AlgebraicGeometry.IsQuasicoherentSectionsEqualizer`, the global-section
equalizer condition for a family of morphisms of affine schemes, and collects the
global-section lemmas for pullbacks of modules used later: compatibility with units,
scalars, composition and isomorphisms, the global sections of the base change of a direct
image along an affine morphism, and the global sections of the pullback of `M~` along
`Spec S ⟶ Spec R`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

namespace AlgebraicGeometry

open scoped ChangeOfRings TensorProduct

namespace SectionsEqualizer

open DCAG.Ample (unitModule)

/-- Restricting a section of `M` along the equality `⊤ = f ⁻¹ᵁ ⊤` of opens of `X` is the
identity of `Γ(M, ⊤)`. -/
public theorem presheafMapTop_id {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) :
    M.presheaf.map (eqToHom (f.preimage_top).symm).op = 𝟙 Γ(M, ⊤) := by
  rw [show (eqToHom (f.preimage_top).symm).op = CategoryTheory.CategoryStruct.id
    (Opposite.op (⊤ : X.Opens)) from rfl]
  exact M.presheaf.map_id _

/-- Restriction along the equality `⊤ = f ⁻¹ᵁ ⊤` fixes every global section of `M`. -/
public theorem presheafMapTop_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (y : Γ(M, ⊤)) :
    M.presheaf.map (eqToHom (f.preimage_top).symm).op y = y :=
  (ConcreteCategory.congr_hom (presheafMapTop_id f M) y).trans (CategoryTheory.id_apply y)

/-- A morphism of `𝒪_X`-modules commutes with restriction of sections along an inclusion of
opens `U ⟶ V`. -/
public lemma moduleHom_app_restrict {X : Scheme.{u}} {M N : X.Modules} (a : M ⟶ N)
    {U V : X.Opens} (i : U ⟶ V) (y : Γ(M, V)) :
    a.app U (M.presheaf.map i.op y) = N.presheaf.map i.op (a.app V y) :=
  ConcreteCategory.congr_hom (a.mapPresheaf.naturality i.op) y

/-- A morphism of `𝒪_X`-modules acts on the sections over `f ⁻¹ᵁ ⊤` as it does on global
sections. -/
public lemma moduleHom_app_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : X.Modules} (a : M ⟶ N) (y : Γ(M, ⊤)) :
    a.app (f ⁻¹ᵁ ⊤) y = a.app ⊤ y :=
  ((presheafMapTop_apply f N (a.app (f ⁻¹ᵁ ⊤) y)).symm.trans
    (moduleHom_app_restrict a (eqToHom (by simp : (⊤ : X.Opens) = f ⁻¹ᵁ ⊤)) y).symm).trans
      (congrArg (fun z => a.app ⊤ z) (presheafMapTop_apply f M y))

/-- On global sections, the forward map of an isomorphism of modules undoes its inverse. -/
public lemma moduleIso_hom_inv_app {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    (y : Γ(G, ⊤)) : e.hom.app ⊤ (e.inv.app ⊤ y) = y :=
  (ConcreteCategory.congr_hom
    (congrArg (fun t => Scheme.Modules.Hom.app t ⊤) (Iso.inv_hom_id e)) y).trans
      (CategoryTheory.id_apply y)

/-- The pullback of a global section of `F` along `f` is its image under the unit of the
pullback–pushforward adjunction. -/
public lemma pullbackGlobalSections_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Y.Modules) (s : Γ(F, ⊤)) :
    pullbackGlobalSections f F s =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app ⊤ s :=
  presheafMapTop_apply f ((Scheme.Modules.pullback f).obj F)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app ⊤ s)

/-- Pulling a global section back along `g` and then along `f` agrees, under
`Scheme.Modules.pullbackComp f g`, with pulling it back along `f ≫ g`. -/
public theorem pullbackGlobalSections_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Modules)
    (s : Γ(F, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app F).app ⊤
      (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj F)
        (pullbackGlobalSections g F s)) =
      pullbackGlobalSections (f ≫ g) F s := by
  have h : ((Scheme.Modules.pullbackComp f g).inv.app F).app ((f ≫ g) ⁻¹ᵁ ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F).app ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback g).obj F)).app (g ⁻¹ᵁ ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s) :=
    congrArg (fun (t : F ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj F))) => t.app ⊤ s)
      (pullbackComp_unit f g F)
  have h2 : ((Scheme.Modules.pullbackComp f g).inv.app F).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F).app ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback g).obj F)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s) :=
    (moduleHom_app_preimage_top (f ≫ g) _ _).symm.trans
      (h.trans (moduleHom_app_preimage_top g _ _))
  have hid : ∀ w : Γ((Scheme.Modules.pullback (f ≫ g)).obj F, ⊤),
      ((Scheme.Modules.pullbackComp f g).hom.app F).app ⊤
        (((Scheme.Modules.pullbackComp f g).inv.app F).app ⊤ w) = w :=
    moduleIso_hom_inv_app ((Scheme.Modules.pullbackComp f g).app F)
  calc
    _ = ((Scheme.Modules.pullbackComp f g).hom.app F).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            ((Scheme.Modules.pullback g).obj F)).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s)) := by
        refine congrArg (fun z => ((Scheme.Modules.pullbackComp f g).hom.app F).app ⊤ z) ?_
        exact (pullbackGlobalSections_unit f ((Scheme.Modules.pullback g).obj F) _).trans
          (congrArg
            (fun z => ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
              ((Scheme.Modules.pullback g).obj F)).app ⊤ z)
            (pullbackGlobalSections_unit g F s))
    _ = ((Scheme.Modules.pullbackComp f g).hom.app F).app ⊤
        (((Scheme.Modules.pullbackComp f g).inv.app F).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F).app ⊤ s)) :=
        congrArg (fun z => ((Scheme.Modules.pullbackComp f g).hom.app F).app ⊤ z) h2.symm
    _ = _ := (hid _).trans (pullbackGlobalSections_unit (f ≫ g) F s).symm

end SectionsEqualizer

end AlgebraicGeometry
