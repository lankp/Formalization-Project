/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/InternalHomSheafAsSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The internal Hom sheaf on a space and its stalks

Let `F` and `G` be sheaves of modules on a ringed space `(X, O_X)`. The internal Hom sheaf of the
ringed site of `X` is the sheaf of `O_X`-modules whose sections over `U` are the morphisms
`F|_U ⟶ G|_U`. If `F` is of finite presentation, then its stalk at `x` is the module of
`O_{X,x}`-linear maps `F_x → G_x`.

## Main definitions

* `DCAG.SheafOfModules.internalHomSheafHom`: the internal Hom sheaf with the description of its
  sections.
* `DCAG.SheafOfModules.internalHomSheafStalkEquiv`: the description of the stalks.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

open DCAG.SheafOfModules.SheafHomStalk

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  (F G : SheafOfModules.{u} (structureSheaf Rc))

/-- The internal Hom sheaf of `F` and `G` with the identification of its sections over `U` with the
morphisms `F|_U ⟶ G|_U`. See also [EGA 0, 4.1.5]. -/
def internalHomSheafHom : SheafHom Rc F G where
  obj := RingedSite.internalHomSheaf (ringedSite Rc) F G
  sectionsEquiv U := by
    change ((restrFun Rc.obj U).obj F.val ⟶ (restrFun Rc.obj U).obj G.val) ≃+
      (F.over U ⟶ G.over U)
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
    intro U c s W hWU m
    change ((smulHom Rc.obj F.val G.val U c s).app (op (Over.mk (homOfLE hWU)))) m = _
    rfl

variable [F.IsFinitePresentation]

/-- If `F` is of finite presentation, then the stalk of the internal Hom sheaf of `F` and `G` at `x`
is the module of `O_{X,x}`-linear maps `F_x → G_x`. -/
@[ega "0 5.2.6"]
def internalHomSheafStalkEquiv (x : X) :
    modStalk (RingedSite.internalHomSheaf (ringedSite Rc) F G) x ≃ₗ[ringStalk Rc x]
      (modStalk F x →ₗ[ringStalk Rc x] modStalk G x) :=
  (sheafHomStalkLinearEquivOfFinitePresentation (internalHomSheafHom Rc F G) x).equiv

/-- The map `F_x → G_x` of the germ of a local homomorphism `s` sends the germ of a section `m` to
the germ of `s(m)`. -/
theorem internalHomSheafStalkEquiv_germ (x : X) (U : Opens X) (hxU : x ∈ U)
    (s : (RingedSite.internalHomSheaf (ringedSite Rc) F G).val.obj (op U))
    (m : (commVal (Rc := Rc) F).obj (op U)) :
    internalHomSheafStalkEquiv Rc F G x
        (germAt (RingedSite.internalHomSheaf (ringedSite Rc) F G) U x hxU s)
        (germAt F U x hxU m)
      = germAt G U x hxU (s.app (op (Over.mk (𝟙 U))) m) :=
  (sheafHomStalkLinearEquivOfFinitePresentation (internalHomSheafHom Rc F G) x).germ_apply
    U hxU s m

end DCAG.SheafOfModules

end
