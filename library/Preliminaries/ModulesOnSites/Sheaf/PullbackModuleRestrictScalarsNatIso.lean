/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackModuleRestrictScalarsNatIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback

/-!
# Inverse images of modules along isomorphic functors
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  {Φ Φ' : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)}
  [PreservesFiniteProducts Φ] [PreservesFiniteProducts Φ']
  (O : Sheaf K RingCat.{ww'}) (e : Φ ⟶ Φ')

section Hom

variable (β : pullbackRingSheaf J Φ O ⟶ pullbackRingSheaf J Φ' O)
  (hβ : (sheafCompose J (forget RingCat.{ww})).map β = e.app (Sheaf.ringSheaf O))
  (G : SheafOfModules.{ww'} O)

include hβ

end Hom

section Iso

variable {Φ Φ'' : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)}
  [PreservesFiniteProducts Φ] [PreservesFiniteProducts Φ'']

/-- An isomorphism `ε : Φ ≅ Φ''` of inverse images and a compatible homomorphism `β` of the inverse
images of `O` define an isomorphism of the inverse images of `O`-modules, after restriction of
scalars along `a` and `b = β ∘ a`. -/
noncomputable def pullbackModuleRestrictScalarsIsoOfNatIso {R : Sheaf J RingCat.{ww}}
    (ε : Φ ≅ Φ'') (β : pullbackRingSheaf J Φ O ⟶ pullbackRingSheaf J Φ'' O)
    (hβ : (sheafCompose J (forget RingCat.{ww})).map β = ε.hom.app (Sheaf.ringSheaf O))
    (a : R ⟶ pullbackRingSheaf J Φ O) (b : R ⟶ pullbackRingSheaf J Φ'' O) (h : a ≫ β = b) :
    pullbackModuleFunctor J Φ O ⋙ SheafOfModules.restrictScalars a ≅
      pullbackModuleFunctor J Φ'' O ⋙ SheafOfModules.restrictScalars b :=
  have h1 : (pullbackModuleFunctor J Φ'' O ⋙ SheafOfModules.restrictScalars β) ⋙
        SheafOfModules.restrictScalars a =
      pullbackModuleFunctor J Φ'' O ⋙ SheafOfModules.restrictScalars (a ≫ β) := rfl
  have h2 : pullbackModuleFunctor J Φ'' O ⋙ SheafOfModules.restrictScalars (a ≫ β) =
      pullbackModuleFunctor J Φ'' O ⋙ SheafOfModules.restrictScalars b :=
    congrArg (fun c ↦ pullbackModuleFunctor J Φ'' O ⋙ SheafOfModules.restrictScalars c) h
  Functor.isoWhiskerRight (pullbackModuleFunctorIsoOfNatIso J O ε β hβ)
      (SheafOfModules.restrictScalars a) ≪≫ eqToIso (h1.trans h2)

end Iso

end DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.RingedToposHom

universe v u w v'' u'' w''

variable {X : RingedTopos.{v, u, w}} {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]

end AlgebraicGeometry.RingedToposHom
