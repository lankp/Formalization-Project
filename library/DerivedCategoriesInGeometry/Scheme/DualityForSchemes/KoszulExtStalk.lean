/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulExtStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulExtComputation
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Preliminaries.Categories.FilteredCardIndex.Basic
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafAsSheafHom
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import SchemeTheory.PropertiesOfSchemes.FiniteColimits.Basic

/-!
# The Ext sheaves of a Koszul-regular quotient, at a stalk

Let `O♯` be a sheaf of commutative rings on a space `X` and suppose that the Koszul complex of `φ :
(O♯)ʳ ⟶ O♯` resolves the quotient `O♯/I`. Then `Ext^m_{O♯}(O♯/I, O♯/I)_x ≅ Hom_{O_x}(⋀ᵐ((O_x)ʳ),
(O♯/I)_x)` at every point `x`.

## Main definitions

* `DCAG.SheafOfModules.ringedSpace`: the space with its sheaf of rings, as a ringed space.
* `DCAG.SheafOfModules.modStalkEquivOfIso`: the linear isomorphism of stalks induced by an
  isomorphism of sheaves of modules.
* `DCAG.RegularSequence.KoszulChainData.extStalkEquiv`: the isomorphism above.

## Main results

* `DCAG.RegularSequence.KoszulChainData.isFinitePresentation_koszulExteriorPower`: the exterior
  powers of `(O♯)ʳ` are of finite presentation.
* `DCAG.RegularSequence.KoszulChainData.extStalkEquiv_germ`: the isomorphism on germs.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace DCAG.SheafOfModules

open DCAG.SheafOfModules.SheafHomStalk

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- A topological space with a sheaf of commutative rings, as a ringed space. -/
@[ega "0 4.1.1"]
def ringedSpace : RingedSpace.{u, u} where
  carrier := X
  presheaf := Rc.obj
  IsSheaf := Rc.property

/-- An isomorphism of sheaves of modules induces a linear isomorphism on every stalk. -/
def modStalkEquivOfIso {M N : SheafOfModules.{u} (structureSheaf Rc)} (e : M ≅ N) (x : X) :
    modStalk M x ≃ₗ[ringStalk Rc x] modStalk N x :=
  LinearEquiv.ofBijective (DCAG.RegularSequence.stalkLin e.hom.val x)
    ((AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap e.hom).1 e.isIso_hom x)

/-- The stalk isomorphism induced by an isomorphism of sheaves of modules carries the germ of a
local section to the germ of its image. -/
theorem modStalkEquivOfIso_germ {M N : SheafOfModules.{u} (structureSheaf Rc)} (e : M ≅ N)
    (x : X) (U : Opens X) (hxU : x ∈ U) (s : (commVal (Rc := Rc) M).obj (op U)) :
    modStalkEquivOfIso Rc e x (germAt M U x hxU s)
      = germAt N U x hxU (e.hom.val.app (op U) s) :=
  DCAG.RegularSequence.stalkLin_germAddHom e.hom.val U hxU s

end DCAG.SheafOfModules

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.SheafOfModules DCAG.SheafOfModules.SheafHomStalk

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}

/-- The free sheaf on `r` generators is of finite presentation. -/
theorem isFinitePresentation_koszulFreeSheaf : (koszulFreeSheaf Rc r).IsFinitePresentation :=
  DCAG.QuasicoherentFiniteColimits.isFinitePresentation_free
    (R := toRingCat (Opens.grothendieckTopology ↥X) Rc) (ULift.{u} (Fin r))

/-- The exterior powers of `(O♯)ʳ` are of finite presentation. -/
theorem isFinitePresentation_koszulExteriorPower (m : ℕ) :
    (A.exteriorPower m).IsFinitePresentation :=
  have : _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
      (R := structureSheafRing (ringedSpace Rc)) (koszulFreeSheaf Rc r) :=
    isFinitePresentation_koszulFreeSheaf Rc (r := r)
  DCAG.SheafOfModules.isFinitePresentation_exteriorPower (X := ringedSpace Rc)
    (koszulFreeSheaf Rc r) A m

/-- For a Koszul complex that resolves the quotient `O♯/I`, the stalk at `x` of `Ext^m_{O♯}(O♯/I,
O♯/I)` is the module of `O_x`-linear maps from the `m`-th exterior power of `(O_x)ʳ` to the stalk of
the quotient. -/
def extStalkEquiv (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation] (m : ℕ)
    (x : X) :
    modStalk
        (derivedSheafExt Rc
          (DerivedCategory.Q.obj
            ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
              (quotient Rc (φ := φ))))
          (DerivedCategory.Q.obj
            ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
              (quotient Rc (φ := φ)))) ((m : ℕ) : ℤ)) x ≃ₗ[ringStalk Rc x]
      (⋀[↑(TopCat.Presheaf.stalk Rc.obj x)]^m (Fin r → ↑(TopCat.Presheaf.stalk Rc.obj x)) →ₗ[
          ringStalk Rc x] modStalk (quotient Rc (φ := φ)) x) :=
  have : _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
      (R := structureSheaf Rc) (A.exteriorPower m) :=
    isFinitePresentation_koszulExteriorPower Rc (A := A) m
  modStalkEquivOfIso Rc (extIsoInternalHomExteriorPower Rc K m) x ≪≫ₗ
    internalHomSheafStalkEquiv Rc (A.exteriorPower m) (quotient Rc (φ := φ)) x ≪≫ₗ
    LinearEquiv.arrowCongr (DCAG.SheafOfModules.exteriorKoszulStalkEquiv A m x)
      (LinearEquiv.refl (ringStalk Rc x) (modStalk (quotient Rc (φ := φ)) x))

/-- The Ext class at `x` of a homomorphism `s : ⋀ᵐ((O♯)ʳ)|_U ⟶ (O♯/I)|_U`, evaluated on the wedge of
basis vectors indexed by `i`, is the germ at `x` of the value of `s` on the corresponding basis
section. -/
theorem extStalkEquiv_germ (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation] (m : ℕ)
    (x : X) (U : Opens X) (hxU : x ∈ U)
    (s : (RingedSite.internalHomSheaf (ringedSite Rc) (A.exteriorPower m)
      (quotient Rc (φ := φ))).val.obj (op U)) (i : Fin m → Fin r) :
    extStalkEquiv Rc K m x
        ((modStalkEquivOfIso Rc (extIsoInternalHomExteriorPower Rc K m) x).symm
          (germAt (RingedSite.internalHomSheaf (ringedSite Rc) (A.exteriorPower m)
            (quotient Rc (φ := φ))) U x hxU s))
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Rc.obj x) m fun j ↦ Pi.single (i j) 1)
      = germAt (quotient Rc (φ := φ)) U x hxU
          (s.app (op (Over.mk (𝟙 U))) (exteriorBasisSection A U m i)) := by
  have hfp : _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
      (R := structureSheaf Rc) (A.exteriorPower m) :=
    isFinitePresentation_koszulExteriorPower Rc (A := A) m
  have hbasis : (DCAG.SheafOfModules.exteriorKoszulStalkEquiv A m x).symm
      (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Rc.obj x) m fun j ↦ Pi.single (i j) 1)
      = germAt (A.exteriorPower m) U x hxU (exteriorBasisSection A U m i) :=
    (LinearEquiv.symm_apply_eq _).2
      (DCAG.SheafOfModules.exteriorKoszulStalkEquiv_germ_exteriorBasisSection A m U hxU i).symm
  rw [extStalkEquiv]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply]
  rw [hbasis]
  exact internalHomSheafStalkEquiv_germ Rc (A.exteriorPower m) (quotient Rc (φ := φ)) x U hxU s
    (exteriorBasisSection A U m i)

end DCAG.RegularSequence.KoszulChainData
