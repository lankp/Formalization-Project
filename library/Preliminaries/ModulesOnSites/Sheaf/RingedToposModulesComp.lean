/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModulesComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules

/-!
# Scalar multiplication on direct and inverse images

Let `P` be a functor from sheaves of sets to types that preserves finite products. The image under
`P` of the sheaf of sets of a sheaf of modules has a scalar multiplication.

## Main results

* `DCAG.Sheaves.ToposPullback.moduleSMulObj_pullbackModuleObj`: the scalar multiplication for an
  inverse image.
* `DCAG.Sheaves.RingedToposModules.moduleSMulObj_pushforwardModules`: the scalar multiplication for
  a direct image.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D1](https://stacks.math.columbia.edu/tag/03D1)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.ToposPullback

universe t ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (O : Sheaf K RingCat.{ww'}) (G : SheafOfModules.{ww'} O)

/-- The scalar multiplication on the image under `P` of the inverse image along `Φ` is that on the
image under `Φ ⋙ P`. -/
lemma moduleSMulObj_pullbackModuleObj (P : Sheaf J (Type ww) ⥤ Type t)
    [PreservesFiniteProducts P]
    (r : P.obj (Φ.obj (Sheaf.ringSheaf O))) (m : P.obj (Φ.obj (Sheaf.moduleSheaf O G))) :
    Sheaf.moduleSMulObj (pullbackRingSheaf J Φ O) (pullbackModuleObj J Φ O G) P r m =
      Sheaf.moduleSMulObj O G (Φ ⋙ P) r m := by
  have : PreservesFiniteProducts (Φ ⋙ P) := inferInstance
  change P.map _ (Functor.prodObjMk r m) =
    (Φ ⋙ P).map (Sheaf.moduleSMulHom O G) (Functor.prodObjMk (P := Φ ⋙ P) r m)
  refine Eq.symm (Eq.trans (congrArg
    (fun n ↦ P.map n (Functor.prodObjMk (P := Φ ⋙ P) r m)) (moduleSMul_map_aux' J Φ O G)) ?_)
  refine Eq.trans (P.map_comp_apply _ _ _) ?_
  congr 1
  rw [Functor.map_prodComparison_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk]

omit [J.HasSheafCompose (forget RingCat.{ww})] in
/-- The addition of an inverse image of a sheaf of modules, read through a further
finite-product-preserving functor `P` to types, is the addition of the original module read
through `Φ ⋙ P`. -/
lemma moduleAddObj_pullbackModuleObj (P : Sheaf J (Type ww) ⥤ Type t)
    [PreservesFiniteProducts P]
    (x y : P.obj (Φ.obj (Sheaf.moduleSheaf O G))) :
    Sheaf.moduleAddObj (pullbackRingSheaf J Φ O) (pullbackModuleObj J Φ O G) P x y =
      Sheaf.moduleAddObj O G (Φ ⋙ P) x y := by
  have : PreservesFiniteProducts (Φ ⋙ P) := inferInstance
  change P.map _ (Functor.prodObjMk x y) =
    (Φ ⋙ P).map (Sheaf.moduleAddHom O G) (Functor.prodObjMk (P := Φ ⋙ P) x y)
  refine Eq.symm (Eq.trans (congrArg
    (fun n ↦ P.map n (Functor.prodObjMk (P := Φ ⋙ P) x y)) (moduleAdd_map_aux' J Φ O G)) ?_)
  refine Eq.trans (P.map_comp_apply _ _ _) ?_
  congr 1
  rw [Functor.map_prodComparison_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk]

end DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.RingedToposModules

open AlgebraicGeometry

universe t w w' w'' v u v' u' v'' u''

section Pushforward

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : RingedToposHom X Y)

/-- The scalar multiplication on the image under `P` of the direct image is that on the image under
`f_* ⋙ P`, composed with `O_D ⟶ f_*O_C`. -/
lemma moduleSMulObj_pushforwardModules
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (P : Sheaf Y.J (Type w') ⥤ Type t) [PreservesFiniteProducts P]
    (r : P.obj (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (m : P.obj (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj M))) :
    Sheaf.moduleSMulObj (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj M) P r m =
      Sheaf.moduleSMulObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
        (f.toToposHom.pushforward ⋙ P)
        (P.map ((sheafCompose Y.J (forget RingCat.{w'})).map f.fSharp) r) m := by
  have : PreservesFiniteProducts (f.toToposHom.pushforward ⋙ P) := inferInstance
  refine Eq.trans (moduleSMulObj_restrictScalars
    (ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    ((pushforwardModuleFunctor f.toToposHom
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).obj
        ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj M)) P r m) ?_
  refine Eq.trans (moduleSMulObj_pullbackModuleObj Y.J f.toToposHom.pushforward
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj M) P _ m) ?_
  refine Eq.trans (moduleSMulObj_restrictScalars f.fSharpInverseImage M
    (f.toToposHom.pushforward ⋙ P) _ m) ?_
  congr 1
  refine Eq.trans ?_ (congrArg (fun n ↦ P.map n r) (fSharp_underlying f)).symm
  exact (P.map_comp_apply _ _ _).symm

/-- The underlying morphism of sheaves of sets of the direct image of a morphism of sheaves of
modules along a morphism of ringed topoi is the direct image of the underlying morphism. -/
lemma moduleSheafFunctor_map_pushforwardModules_map
    {M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (α : M ⟶ N) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        ((pushforwardModules f).map α) =
      f.toToposHom.pushforward.map
        ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map α) :=
  Sheaf.hom_ext_sections fun _ _ ↦ rfl

end Pushforward

end DCAG.Sheaves.RingedToposModules

end
