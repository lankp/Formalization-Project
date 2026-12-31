/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPushforwardComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesComp
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp

/-!
# Successive direct images of sheaves of modules

Let `f` and `g` be composable morphisms of ringed topoi.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso`: the isomorphism `(g ∘ f)_* ≅ g_* ∘
  f_*` on sheaves of modules.

## Main results

* `AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso_underlying`: on sheaves of sets, it is
  that of the direct images of sheaves of sets.

## References

* [Stacks Project, Tag 0D6E](https://stacks.math.columbia.edu/tag/0D6E)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.RingedTopos

universe v u w

/-- The category of sheaves of modules on a ringed topos, taken over the sheaf of rings
underlying its structure sheaf. -/
abbrev Modules (X : RingedTopos.{v, u, w})
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :=
  SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)

end AlgebraicGeometry.RingedTopos

namespace AlgebraicGeometry.RingedToposHom

universe w w' w'' v u v' u' v'' u''

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]

/-- On underlying sheaves of rings, the structure map of a composite is the structure map of
the second morphism followed by the direct image, under the second morphism, of the structure
map of the first. -/
lemma comp_structureRingMap_underlying (g : RingedToposHom Y Z) (f : RingedToposHom X Y) :
    (sheafCompose Z.J (forget RingCat.{w''})).map (g.comp f).structureRingMap =
      (sheafCompose Z.J (forget RingCat.{w''})).map g.structureRingMap ≫
        g.toToposHom.pushforward.map
          ((sheafCompose Y.J (forget RingCat.{w'})).map f.structureRingMap) :=
  comp_fSharp_forget g f

section Modules

open DCAG.Sheaves.RingedToposModules

variable [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]

omit [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- The direct image of sheaves of modules along a morphism of ringed topoi is additive. -/
theorem pushforwardModules_additive (f : RingedToposHom X Y) :
    (pushforwardModules f).Additive :=
  inferInstanceAs (pushforwardModuleFunctor f.toToposHom
    ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) ⋙
    SheafOfModules.restrictScalars f.structureRingMap).Additive

attribute [instance] pushforwardModules_additive

/-- The underlying morphism of sheaves of sets of a direct image of a morphism of sheaves of
modules is the direct image of the underlying morphism. -/
lemma moduleSheafFunctor_map_pushforwardModules_map (f : RingedToposHom X Y)
    {M N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)}
    (φ : M ⟶ N) :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map
        ((pushforwardModules f).map φ) =
      f.toToposHom.pushforward.map
        ((Sheaf.moduleSheafFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)).map φ) :=
  Sheaf.hom_ext_sections fun _ _ ↦ rfl

/-- The scalar multiplication of the direct image `f_*M`, under a functor `P` to types that
preserves finite products, is the scalar multiplication of `M` along the structure map of `f`. -/
private lemma moduleSMulObj_pushforwardModules (f : RingedToposHom X Y)
    (M : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
    (P : Sheaf Y.J (Type w') ⥤ Type w'') [PreservesFiniteProducts P]
    (r : P.obj (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)))
    (x : P.obj (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
      ((pushforwardModules f).obj M))) :
    Sheaf.moduleSMulObj _ ((pushforwardModules f).obj M) P r x =
      Sheaf.moduleSMulObj ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M
        (f.toToposHom.pushforward ⋙ P)
        (P.map ((sheafCompose Y.J (forget RingCat.{w'})).map f.structureRingMap) r) x :=
  (moduleSMulObj_restrictScalars f.structureRingMap
    (pullbackModuleObj Y.J f.toToposHom.pushforward
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M) P r x).trans
    (moduleSMulObj_pullbackModuleObj Y.J f.toToposHom.pushforward _ M P _ x)

/-- The scalar multiplications of `(g ∘ f)_*M` and of `g_*(f_*M)` agree. -/
private lemma smul_pushforwardModules_comp (g : RingedToposHom Y Z) (f : RingedToposHom X Y)
    (M : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) (V : Z.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J)) Z.O)))
    (x : (Sheaf.sectionsFunctor Z.J V).obj (Sheaf.moduleSheaf
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J)) Z.O)
      ((pushforwardModules (g.comp f)).obj M))) :
    (Sheaf.sectionsFunctor Z.J V).map
        (Sheaf.moduleSMulHom _ ((pushforwardModules (g.comp f)).obj M)) (Functor.prodObjMk r x) =
      (Sheaf.sectionsFunctor Z.J V).map (Sheaf.moduleSMulHom _
        ((pushforwardModules g).obj ((pushforwardModules f).obj M))) (Functor.prodObjMk r x) := by
  have hscal := (congrArg (fun m ↦ (Sheaf.sectionsFunctor Z.J V).map m r)
      (comp_structureRingMap_underlying g f)).trans
    ((Sheaf.sectionsFunctor Z.J V).map_comp_apply _ _ r)
  refine (moduleSMulObj_pushforwardModules (g.comp f) M (Sheaf.sectionsFunctor Z.J V) r x).trans
    ((congrArg (fun z ↦ Sheaf.moduleSMulObj _ M ((f.toToposHom.pushforward ⋙
      g.toToposHom.pushforward) ⋙ Sheaf.sectionsFunctor Z.J V) z x) hscal).trans ?_)
  exact ((moduleSMulObj_pushforwardModules g ((pushforwardModules f).obj M)
    (Sheaf.sectionsFunctor Z.J V) r x).trans (moduleSMulObj_pushforwardModules f M
      (g.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Z.J V) _ x)).symm

/-- The comparison isomorphism `(g ∘ f)_*M ≅ g_*(f_*M)` of sheaves of modules, for a single module
`M`. -/
noncomputable def pushforwardModulesCompIsoApp (g : RingedToposHom Y Z)
    (f : RingedToposHom X Y)
    (M : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :
    (pushforwardModules (g.comp f)).obj M ≅
      (pushforwardModules g).obj ((pushforwardModules f).obj M) where
  hom := ofSheafHom (𝟙 _)
    (fun V x y ↦ (moduleAddObj_pullbackModuleObj Y.J f.toToposHom.pushforward
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M
      (g.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Z.J V) x y).symm)
    (fun V r x ↦ by
      exact (Sheaf.sectionsFunctor_map_moduleSMulHom _
        ((pushforwardModules (g.comp f)).obj M) V r x).symm.trans
        ((smul_pushforwardModules_comp g f M V r x).trans
          (Sheaf.sectionsFunctor_map_moduleSMulHom _
            ((pushforwardModules g).obj ((pushforwardModules f).obj M)) V r x)))
  inv := ofSheafHom (𝟙 _)
    (fun V x y ↦ moduleAddObj_pullbackModuleObj Y.J f.toToposHom.pushforward
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M
      (g.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Z.J V) x y)
    (fun V r x ↦ by
      exact (Sheaf.sectionsFunctor_map_moduleSMulHom _
        ((pushforwardModules g).obj ((pushforwardModules f).obj M)) V r x).symm.trans
        ((smul_pushforwardModules_comp g f M V r x).symm.trans
          (Sheaf.sectionsFunctor_map_moduleSMulHom _
            ((pushforwardModules (g.comp f)).obj M) V r x)))
  hom_inv_id := hom_ext_moduleSheafFunctor rfl
  inv_hom_id := hom_ext_moduleSheafFunctor rfl

/-- The canonical isomorphism `(g ∘ f)_* ≅ f_* ⋙ g_*` for direct images of sheaves of
modules along morphisms of ringed topoi. -/
noncomputable def pushforwardModulesCompIso (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z) :
    pushforwardModules (g.comp f) ≅ pushforwardModules f ⋙ pushforwardModules g :=
  NatIso.ofComponents (pushforwardModulesCompIsoApp g f) fun φ ↦
    hom_ext_moduleSheafFunctor (Sheaf.hom_ext_sections fun V s ↦
      (congrArg (fun m ↦ (g.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Z.J V).map m s)
        (moduleSheafFunctor_map_pushforwardModules_map f φ)).symm)

/-- The composition isomorphism has the canonical underlying map: after the underlying-sheaf
comparisons it is the identity on successive direct images. -/
theorem pushforwardModulesCompIso_underlying (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z)
    (M : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J)) Z.O)).map
        ((pushforwardModulesCompIso f g).hom.app M) ≫
      (pushforwardModulesUnderlyingIso g).hom.app ((pushforwardModules f).obj M) ≫
        g.toToposHom.pushforward.map
          ((pushforwardModulesUnderlyingIso f).hom.app M) =
      (pushforwardModulesUnderlyingIso (g.comp f)).hom.app M := by
  have h1 : (Sheaf.moduleSheafFunctor
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J)) Z.O)).map
      ((pushforwardModulesCompIso f g).hom.app M) = 𝟙 _ := rfl
  have h2 : (pushforwardModulesUnderlyingIso g).hom.app
      ((pushforwardModules f).obj M) = 𝟙 _ := rfl
  have h3 : (pushforwardModulesUnderlyingIso f).hom.app M = 𝟙 _ := rfl
  have h4 : (pushforwardModulesUnderlyingIso (g.comp f)).hom.app M = 𝟙 _ := rfl
  simp only [h1, h2, h3, h4]
  exact ((Category.id_comp _).trans (Category.id_comp _)).trans
    (CategoryTheory.Functor.map_id _ _)

end Modules

end AlgebraicGeometry.RingedToposHom

end
