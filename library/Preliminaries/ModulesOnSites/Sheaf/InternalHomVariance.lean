/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomVariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Internal Hom of sheaves of modules preserves limits

Let `F` be a sheaf of modules on a ringed site.

## Main definitions

* `DCAG.SheafOfModules.InternalHom.internalHomSecondFunctor`: the functor `Hom(F, -)`.

## Main results

* `DCAG.SheafOfModules.InternalHom.internalHomSecondFunctor_preservesLimits`: it preserves limits.

## References

* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules.InternalHom

universe v u w m

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O : Sheaf J CommRingCat.{w})

/-- Internal Hom from a fixed sheaf of modules, functorial by postcomposition in the
target. -/
noncomputable def internalHomSecondFunctor
    (F : _root_.SheafOfModules.{max u v w m} (Tensor.ringSheaf O)) :
    _root_.SheafOfModules.{max u v w m} (Tensor.ringSheaf O) ⥤
      _root_.SheafOfModules.{max u v w m} (Tensor.ringSheaf O) where
  obj G := ⟨internalHom O.obj F.val G.val,
    internalHom_isSheaf O.obj F.val G.val G.isSheaf⟩
  map f := ⟨DCAG.PresheafOfModules.InternalHom.internalHomMapRight O.obj F.val f.val⟩
  map_id G := _root_.SheafOfModules.hom_ext <|
    (DCAG.PresheafOfModules.InternalHom.internalHomSecondFunctor.{v, u, w, m}
      O.obj F.val).map_id G.val
  map_comp f g := _root_.SheafOfModules.hom_ext <|
    (DCAG.PresheafOfModules.InternalHom.internalHomSecondFunctor.{v, u, w, m}
      O.obj F.val).map_comp f.val g.val

/-- The functor `Hom(F, -)` on sheaves of modules preserves limits. -/
@[stacks 03EN "sheaf_second_variable", sga "4 IV 12.2" "partial"]
noncomputable instance internalHomSecondFunctor_preservesLimits
    (F : _root_.SheafOfModules.{max u v w m} (Tensor.ringSheaf O)) :
    PreservesLimits (internalHomSecondFunctor.{v, u, w, m} J O F) := by
  let e : internalHomSecondFunctor.{v, u, w, m} J O F ⋙
      _root_.SheafOfModules.forget.{max u v w m} (Tensor.ringSheaf O) ≅
      _root_.SheafOfModules.forget.{max u v w m} (Tensor.ringSheaf O) ⋙
        DCAG.PresheafOfModules.InternalHom.internalHomSecondFunctor.{v, u, w, m}
          O.obj F.val := by
    refine NatIso.ofComponents (fun G => Iso.refl _) ?_
    intro G H f
    apply _root_.PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  have hRight : PreservesLimits
      (_root_.SheafOfModules.forget.{max u v w m} (Tensor.ringSheaf O) ⋙
        DCAG.PresheafOfModules.InternalHom.internalHomSecondFunctor.{v, u, w, m}
          O.obj F.val) :=
    @comp_preservesLimits _ _ _ _ _ _ _ _
      (_root_.SheafOfModules.forgetPreservesLimitsOfSize _)
      (DCAG.PresheafOfModules.InternalHom.internalHomSecondFunctor_preservesLimits O.obj F.val)
  have hUnderlying : PreservesLimits
      (internalHomSecondFunctor.{v, u, w, m} J O F ⋙
        _root_.SheafOfModules.forget.{max u v w m} (Tensor.ringSheaf O)) :=
    @preservesLimits_of_natIso _ _ _ _ _ _ e.symm hRight
  let := (_root_.SheafOfModules.fullyFaithfulForget.{max u v w m}
    (DCAG.SheafOfModules.Tensor.ringSheaf O)).full
  let := (_root_.SheafOfModules.fullyFaithfulForget.{max u v w m}
    (DCAG.SheafOfModules.Tensor.ringSheaf O)).faithful
  exact preservesLimits_of_reflects_of_preserves _
    (_root_.SheafOfModules.forget.{max u v w m} (Tensor.ringSheaf O))

end DCAG.SheafOfModules.InternalHom

end
