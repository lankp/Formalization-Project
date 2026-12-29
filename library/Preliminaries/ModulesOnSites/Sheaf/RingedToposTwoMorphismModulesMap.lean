/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposTwoMorphismModulesMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Sheaves of modules along a 2-morphism of morphisms of ringed topoi

Let `f, g : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be two morphisms of ringed topoi in the sense of
Stacks 01D3 part (2) and let `t : f ⟶ g` be a 2-morphism between them in the sense of
Stacks 04IC: a transformation `t : f_* ⟶ g_*` of the underlying direct-image functors whose value
at `O_C` carries the structure map of `f` to the structure map of `g`. This file produces the
induced transformation of the direct images of sheaves of modules of Stacks 03D6 part (1), and
the adjoint transformation of the pullbacks of Stacks 03D6 part (2), which runs the other way.

Invertibility is not used here — a 2-morphism gives a map of direct images and, by the two
adjunctions, a map of pullbacks. The invertible case,
`Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphismModules`, builds its
isomorphism out of these declarations applied to a 2-isomorphism and to its inverse. The
non-invertible case is what states a *transition* map, which Stacks 07TF asks to be an
isomorphism rather than assuming it is one.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.TwoMorphism.pushforwardModulesMap`: the transformation
  `f_* ⟶ g_*` of direct images of sheaves of modules induced by a 2-morphism.

## Main results

* `AlgebraicGeometry.RingedToposHom.TwoMorphism.moduleSheafFunctor_map_pushforwardModulesMap`:
  on underlying sheaves of sets the induced transformation *is* the given 2-morphism, so it is
  pinned down rather than merely exhibited.

## Implementation notes

The underlying sheaf of sets of a direct image of a sheaf of modules is the direct image of its
underlying sheaf of sets on the nose, so the component of the 2-morphism at that sheaf is already
a candidate; what has to be checked is that it is additive and linear, and both are read on
sections, where the operations of a direct image are the operations of the module transported
along `f_* ⋙ Γ(Z, -)`. Additivity is `CategoryTheory.Sheaf.moduleAddObj_naturality` and linearity
is `CategoryTheory.Sheaf.moduleSMulObj_naturality` followed by the observation that the
2-morphism carries the scalar `f♯r` to `g♯r`, which is its compatibility with the structure maps.
This is the argument of the invertible case with the inverse direction deleted.

The mate is taken with `CategoryTheory.conjugateEquiv` at the adjunctions of Stacks 03D7, so the
induced map of pullbacks is the unique one whose transpose is the map of direct images.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Definition 18.2.2 (Tag 04IC)](https://stacks.math.columbia.edu/tag/04IC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
  DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.RingedToposHom.TwoMorphism

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  {f g : RingedToposHom X Y} (t : TwoMorphism f g)
  (F : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))

/-- The comparison of the underlying sheaves of sets of the two direct images of a sheaf of
modules along 2-morphic morphisms of ringed topoi: the 2-morphism evaluated at the underlying
sheaf of sets of the module.

A `def` with an ascribed type. The underlying sheaf of sets of a direct image of a sheaf of
modules *is* the direct image of the underlying sheaf of sets, but the two spellings are not
syntactically equal; ascribing the type discharges the identification once. -/
def pushforwardSheafMap :
    Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
        ((pushforwardModules f).obj F) ⟶
      Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
          ((pushforwardModules g).obj F) :=
  t.t.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) F)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- The 2-morphism, read on sections of the underlying sheaves of sets over an object of the
target site, carries the structure map of `f` to the structure map of `g`. This is
`AlgebraicGeometry.RingedToposHom.TwoMorphism.commutes` applied to a section. -/
theorem sectionsFunctor_map_t_app_fSharpRing (Z : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))) :
    (Sheaf.sectionsFunctor Y.J Z).map
        (t.t.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)))
        ((Sheaf.sectionsFunctor Y.J Z).map
          ((sheafCompose Y.J (forget RingCat.{w'})).map f.fSharpRing) r) =
      (Sheaf.sectionsFunctor Y.J Z).map
        ((sheafCompose Y.J (forget RingCat.{w'})).map g.fSharpRing) r :=
  have h : (sheafCompose Y.J (forget RingCat.{w'})).map f.fSharpRing ≫
      t.t.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) =
      (sheafCompose Y.J (forget RingCat.{w'})).map g.fSharpRing := t.commutes
  ((Sheaf.sectionsFunctor Y.J Z).map_comp_apply _ _ r).symm.trans
    (congrArg (fun m ↦ (Sheaf.sectionsFunctor Y.J Z).map m r) h)

/-- The comparison of the two direct images is additive on sections: both additions are the
addition of the module transported along the direct image, and a natural transformation of the
two transporting functors carries the one to the other. -/
theorem sectionsFunctor_map_pushforwardSheafMap_add (Z : Y.Cᵒᵖ)
    (x y : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
        ((pushforwardModules f).obj F))) :
    (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) (x + y) =
      (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) x +
        (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) y :=
  (congrArg ((Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F))
      (f.pushforwardModules_add F Z x y)).trans
    ((Sheaf.moduleAddObj_naturality ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) F
          (Functor.whiskerRight t.t (Sheaf.sectionsFunctor Y.J Z)) x y).trans
      (g.pushforwardModules_add F Z _ _).symm)

/-- The comparison of the two direct images is linear on sections: both scalar actions are the
action of the module transported along the direct image, with the scalar carried along the
structure map, and the 2-morphism carries the one structure map to the other. -/
theorem sectionsFunctor_map_pushforwardSheafMap_smul (Z : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)))
    (x : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
        ((pushforwardModules f).obj F))) :
    (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) (r • x) =
      r • (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) x :=
  (congrArg ((Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F))
      (f.pushforwardModules_smul F Z r x)).trans
    ((Sheaf.moduleSMulObj_naturality ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) F
          (Functor.whiskerRight t.t (Sheaf.sectionsFunctor Y.J Z)) _ x).trans
      ((congrArg (fun s ↦
            Sheaf.moduleSMulObj ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) F
              (g.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Y.J Z) s
              ((Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) x))
          (t.sectionsFunctor_map_t_app_fSharpRing Z r)).trans
        (g.pushforwardModules_smul F Z r _).symm))

/-- **The direct images of a sheaf of modules along 2-morphic morphisms of ringed topoi are
compared by the 2-morphism.** The comparison is the 2-morphism evaluated at the underlying sheaf
of sets of the module. -/
def pushforwardModulesMapApp : (pushforwardModules f).obj F ⟶ (pushforwardModules g).obj F :=
  ofSheafHom (t.pushforwardSheafMap F)
    (t.sectionsFunctor_map_pushforwardSheafMap_add F)
    (t.sectionsFunctor_map_pushforwardSheafMap_smul F)

/-- **Stacks 03D6 part (1) is functorial in a 2-morphism of morphisms of ringed topoi.** A
2-morphism `f ⟶ g` induces a transformation `f_* ⟶ g_*` of the direct images of sheaves of
modules. Its components are
`AlgebraicGeometry.RingedToposHom.TwoMorphism.pushforwardModulesMapApp`, and naturality holds on
underlying sheaves of sets, where both functors are a direct image and the comparison is the
naturality of the 2-morphism. -/
def pushforwardModulesMap : pushforwardModules f ⟶ pushforwardModules g where
  app M := t.pushforwardModulesMapApp M
  naturality M N φ :=
    hom_ext_moduleSheafFunctor
      (((Sheaf.moduleSheafFunctor
              ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map_comp
            ((pushforwardModules f).map φ) (t.pushforwardModulesMapApp N)).trans
        ((t.t.naturality ((Sheaf.moduleSheafFunctor
            ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)).map φ)).trans
          ((Sheaf.moduleSheafFunctor
              ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map_comp
            (t.pushforwardModulesMapApp M) ((pushforwardModules g).map φ)).symm))

/-- On underlying sheaves of sets the induced transformation of direct images of sheaves of
modules *is* the given 2-morphism. A morphism of sheaves of modules is determined by its
underlying morphism of sheaves of sets, so this pins the transformation down. -/
@[simp]
theorem moduleSheafFunctor_map_pushforwardModulesMap :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map
        (t.pushforwardModulesMap.app F) =
      t.pushforwardSheafMap F :=
  rfl

/-! ## Appending a further morphism of ringed topoi

A 2-morphism need not be invertible, and then neither of the two transformations above is. What
happens in practice is that the 2-morphism becomes invertible once a further morphism of ringed
topoi `k : Y ⟶ Z` is appended to it — the situation of two morphisms that agree only after being
composed with a third. The two statements below carry that invertibility to sheaves of modules.

Both are proved here, in the general setting, rather than at the morphisms of ringed topoi a
consumer has in hand: the underlying sheaf of sets of a direct image of modules is the direct
image of the underlying sheaf of sets by `Eq.refl`, and that definitional identity is cheap while
the morphisms of ringed topoi are variables and expensive once they are concrete terms. -/

end AlgebraicGeometry.RingedToposHom.TwoMorphism

end
