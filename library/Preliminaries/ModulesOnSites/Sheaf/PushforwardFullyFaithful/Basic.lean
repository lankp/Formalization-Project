/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardFullyFaithful/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom

/-!
# The direct image of sheaves of modules along a morphism of ringed topoi

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.pushforwardModules`: the direct image of sheaves of modules
  along `f`.
* `AlgebraicGeometry.RingedToposHom.pushforwardModulesUnderlyingIso`: its sheaf of sets is the
  direct image of the sheaf of sets.

## References

* [Stacks Project, Lemma 18.29.2 (Tag 08M3)](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward

universe v u w v' u' w'

namespace AlgebraicGeometry

namespace RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  (f : RingedToposHom X Y)

/-- The structure map `f♯ : O_D ⟶ f_*O_C` of a morphism of ringed topoi, read as a morphism of the
underlying sheaves of rings. -/
noncomputable def structureRingMap :
    (DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O ⟶
      pushforwardRingSheaf f.toToposHom ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) :=
  (DCAG.forgetCommRingSheaf Y.J).map f.fSharp

/-- The direct image of sheaves of modules along a morphism of ringed topoi, with scalars restricted
along the structure map. -/
noncomputable def pushforwardModules :
    SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) ⥤
      SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) :=
  pushforwardModulesAlong f.toToposHom ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)
    f.structureRingMap

/-- The sheaf of sets of the direct image of a sheaf of modules is the direct image of its sheaf of
sets. -/
noncomputable def pushforwardModulesUnderlyingIso :
    f.pushforwardModules ⋙
        Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) ≅
      Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) ⋙
        f.toToposHom.pushforward :=
  Iso.refl _

end RingedToposHom

end AlgebraicGeometry

end
