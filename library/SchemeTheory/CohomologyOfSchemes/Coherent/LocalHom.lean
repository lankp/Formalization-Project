/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/LocalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.Tags.StacksAttribute

/-!
# Extending a homomorphism of stalks to an open neighbourhood

A homomorphism from the stalk of a finitely presented sheaf of modules on a ringed space to the
stalk of any sheaf of modules is induced by a homomorphism of the restrictions to some open
neighbourhood of the point.

## Implementation notes

The equality of stalk maps is stated on germs of sections over all smaller open neighbourhoods.
That identifies the induced map without choosing an isomorphism between the stalk of a
restricted module and the original stalk.

The locally Noetherian and coherence hypotheses of the source imply finite presentation of the
source module, which is the only property the argument uses. The proof reads the given stalk map
as a germ of the internal hom, which is legitimate because the canonical map from the stalk of
the internal hom to the module of maps of stalks is an isomorphism for a finitely presented
source. The internal hom is packaged as a `SheafHom`, whose section identifications are the
internal-hom presheaf of a ringed space together with its two naturality properties.

## References

* [Stacks Project, Tag 01Y4](https://stacks.math.columbia.edu/tag/01Y4)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules.SheafHomStalk

/-- The internal hom of two sheaves of modules on a ringed space, packaged as a `SheafHom`:
its underlying object is the internal-hom presheaf of Tag 03EM, which is a sheaf because the
target is, and its section identifications and naturality properties hold by definition of that
presheaf. -/
public noncomputable def internalSheafHom
    (X : TopCat.{u}) (Rc : TopCat.Sheaf CommRingCat.{u} X)
    (F G : SheafOfModules.{u} (structureSheaf Rc)) : SheafHom Rc F G where
  obj :=
    { val := internalHom Rc.obj F.val G.val
      isSheaf := internalHom_isSheaf Rc.obj F.val G.val G.isSheaf }
  sectionsEquiv U := by
    change ((restrFun Rc.obj U).obj F.val ⟶
      (restrFun Rc.obj U).obj G.val) ≃+ (F.over U ⟶ G.over U)
    let e : (F.over U ⟶ G.over U) ≃
        ((restrFun Rc.obj U).obj F.val ⟶ (restrFun Rc.obj U).obj G.val) :=
      (SheafOfModules.fullyFaithfulForget ((structureSheaf Rc).over U)).homEquiv
        (X := F.over U) (Y := G.over U)
    exact
      { toFun := e.symm
        invFun := e
        left_inv := e.apply_symm_apply
        right_inv := e.symm_apply_apply
        map_add' := by
          intro f g
          apply e.injective
          simp only [Equiv.apply_symm_apply]
          rfl }
  restrict_natural := by
    intro U V hVU s W hWV m
    change ((homRestr Rc.obj F.val G.val (homOfLE hVU) s).app
      (op (Over.mk (homOfLE hWV)))) m = _
    rfl
  smul_natural := by
    intro U r s W hWU m
    change ((smulHom Rc.obj F.val G.val U r s).app
      (op (Over.mk (homOfLE hWU)))) m = _
    rfl

end DCAG.SheafOfModules.SheafHomStalk
