/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/HomComplexCohomologyProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCohomologyProduct
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafExt
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.CompositionCohomologyProduct
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The composition product on the cohomology of an internal Hom complex

Let `K`, `L`, `M` be complexes of modules on a ringed space `(X, O_X)`. The composition
`SheafHom^•(L, M) ⊗ SheafHom^•(K, L) ⟶ SheafHom^•(K, M)` gives an associative product
`Hⁱ(SheafHom(L, M)) ⊗ Hʲ(SheafHom(K, L)) ⟶ Hⁱ⁺ʲ(SheafHom(K, M))`. For `K = L = M` the cohomology
sheaves form a sheaf of graded algebras.

## Main definitions

* `DCAG.SheafOfModules.homologyMul`: the product.
* `DCAG.SheafOfModules.homologyGradedAlgebra`: the sheaf of graded algebras.

## Main results

* `DCAG.SheafOfModules.homologyMul_assoc`: the associativity of the product.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Category Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive monoidalSpace'
  symmetricSpace' monoidalPreadditiveSpace' monoidalClosedSpace' preservesColimitTensorRightSpace'
  preservesFiniteColimitsTensorRight' preservesFiniteColimitsTensorLeft'

attribute [local instance] RingedSite.ringSheafSectionsCommRing
  RingedSite.presheafOfModulesMonoidalCategory
  RingedSite.curriedTensorPreservesZeroMorphisms
  RingedSite.curriedTensorObjPreservesZeroMorphisms

variable {X : TopCat.{u}} (Rc : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheafification of presheaves of modules is additive. -/
local instance sheafificationAdditive' :
    (Tensor.sheafification.{u, u, u, u} Rc).Additive :=
  Tensor.sheafification_additive Rc

/-- The product `Hⁱ(SheafHom(L, M)) × Hʲ(SheafHom(K, L)) ⟶ Hⁱ⁺ʲ(SheafHom(K, M))` as a bilinear map
on sections. -/
def homologyMul
    (K L M : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ) (i j : ℤ) :
    _root_.DCAG.BilinearMap
      ((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.homology i).val
      ((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.homology j).val
      ((RingedSite.sheafHomComplex (ringedSite Rc) K M).obj.homology (i + j)).val :=
  RingedSite.homologyMul (ringedSite Rc) K L M i j

section Summand

variable (K L M : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ)

/-- The composition of a cocycle of `SheafHom^•(L, M)` and a cocycle of `SheafHom^•(K, L)` is a
cocycle of `SheafHom^•(K, M)`. -/
def cycleComposition (i j : ℤ) :
    (RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.cycles i ⊗
        (RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.cycles j ⟶
      (RingedSite.sheafHomComplex (ringedSite Rc) K M).obj.cycles (i + j) :=
  RingedSite.cycleComposition (ringedSite Rc) K L M i j

/-- The composite of two cocycles is the composite of the sections. -/
theorem iCycles_cycleComposition_pureSection (i j : ℤ) (U : Opens ↥X)
    (x : ((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.cycles i).val.obj (op U))
    (y : ((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.cycles j).val.obj (op U)) :
    (((RingedSite.sheafHomComplex (ringedSite Rc) K M).obj.iCycles (i + j)).val.app (op U))
        ((cycleComposition Rc K L M i j).val.app (op U)
          (((Tensor.sheafificationForgetAdjunction Rc).unit.app
              (((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.cycles i).val ⊗
                ((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.cycles j).val)).app (op U)
            (x ⊗ₜ[(Tensor.ringSheaf.{u, u, u} Rc).obj.obj (op U)] y))) =
      RingedSite.compositionSection (ringedSite Rc) U i j (i + j) rfl
        ((((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.iCycles i).val.app (op U)) x)
        ((((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.iCycles j).val.app (op U)) y) :=
  RingedSite.iCycles_cycleComposition_pureSection (ringedSite Rc) K L M i j U x y

/-- The product of the classes of two cocycles is the class of their composite. -/
theorem homologyMul_app_homologyπ (i j : ℤ) (U : Opens ↥X)
    (x : ((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.cycles i).val.obj (op U))
    (y : ((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.cycles j).val.obj (op U)) :
    (homologyMul Rc K L M i j).app (op U)
        (((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.homologyπ i).val.app (op U) x)
        (((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.homologyπ j).val.app (op U) y) =
      ((RingedSite.sheafHomComplex (ringedSite Rc) K M).obj.homologyπ (i + j)).val.app (op U)
        ((cycleComposition Rc K L M i j).val.app (op U)
          (((Tensor.sheafificationForgetAdjunction Rc).unit.app
              (((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.cycles i).val ⊗
                ((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.cycles j).val)).app (op U)
            (x ⊗ₜ[(Tensor.ringSheaf.{u, u, u} Rc).obj.obj (op U)] y))) :=
  RingedSite.homologyMul_app_homologyπ (ringedSite Rc) K L M i j U x y

end Summand

section Lifting

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Two sections of a separated presheaf of modules agree if they agree after restriction along all
simultaneous local lifts of three sections along three locally surjective morphisms. -/
theorem eq_of_forall_lift₃
    {Q M₁ M₂ M₃ N₁ N₂ N₃ : PresheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc).obj}
    (hQ : Presheaf.IsSeparated (Opens.grothendieckTopology ↥X) Q.presheaf)
    (α₁ : M₁ ⟶ N₁) (α₂ : M₂ ⟶ N₂) (α₃ : M₃ ⟶ N₃)
    [PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥X) α₁]
    [PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥X) α₂]
    [PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥X) α₃]
    {V : (Opens ↥X)ᵒᵖ} (a₁ : N₁.obj V) (a₂ : N₂.obj V) (a₃ : N₃.obj V) (u v : Q.obj V)
    (h : ∀ {W : (Opens ↥X)ᵒᵖ} (f : V ⟶ W) (m₁ : M₁.obj W) (m₂ : M₂.obj W) (m₃ : M₃.obj W),
      α₁.app W m₁ = N₁.map f a₁ → α₂.app W m₂ = N₂.map f a₂ → α₃.app W m₃ = N₃.map f a₃ →
      Q.map f u = Q.map f v) :
    u = v :=
  RingedSite.eq_of_forall_lift₃ (ringedSite Rc) hQ α₁ α₂ α₃ a₁ a₂ a₃ u v h

end Lifting

section Transport

variable (P : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ)

/-- The internal Hom complex `SheafHom^•(P, P)`. It is reducible since it only abbreviates the one
of the ringed site. -/
abbrev endComplex : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ :=
  (RingedSite.sheafHomComplex (ringedSite Rc) P P).obj

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Transporting a degree commutes with restriction. -/
theorem castHom_map (Y : ℤ → SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) {a b : ℤ}
    (hab : a = b)
    {V W : (Opens ↥X)ᵒᵖ} (f : V ⟶ W) (w : (Y a).val.obj V) :
    (Y b).val.map f (_root_.SheafOfModules.castHom Y hab V w) =
      _root_.SheafOfModules.castHom Y hab W ((Y a).val.map f w) :=
  RingedSite.castHom_map (ringedSite Rc) Y hab f w

/-- Transporting a degree commutes with taking the class of a cycle. -/
theorem castHom_homologyπ
    (E : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ) {a b : ℤ}
    (hab : a = b) (V : (Opens ↥X)ᵒᵖ) (w : (E.cycles a).val.obj V) :
    _root_.SheafOfModules.castHom (fun d ↦ E.homology d) hab V
        ((E.homologyπ a).val.app V w) =
      (E.homologyπ b).val.app V
        (_root_.SheafOfModules.castHom (fun d ↦ E.cycles d) hab V w) :=
  RingedSite.castHom_homologyπ (ringedSite Rc) E hab V w

/-- Transporting a degree commutes with the inclusion of cycles into the complex. -/
theorem castHom_iCycles
    (E : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ) {a b : ℤ}
    (hab : a = b) (V : (Opens ↥X)ᵒᵖ) (w : (E.cycles a).val.obj V) :
    ((E.iCycles b).val.app V)
        (_root_.SheafOfModules.castHom (fun d ↦ E.cycles d) hab V w) =
      _root_.SheafOfModules.castHom (fun d ↦ E.X d) hab V
        (((E.iCycles a).val.app V) w) :=
  RingedSite.castHom_iCycles (ringedSite Rc) E hab V w

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Transporting the total degree of a pairing of local sections changes nothing: the total
degree is a parameter of `AlgebraicGeometry.RingedSite.compositionSection`, constrained by a
hypothesis, and the hypothesis is a proposition. -/
theorem castHom_compositionSection
    (K L M : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ)
    (p q n n' : ℤ) (hn : p + q = n) (hn' : p + q = n')
    (hnn' : n = n') (W : Opens ↥X)
    (β : ((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.X p).val.obj (op W))
    (γ : ((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.X q).val.obj (op W)) :
    _root_.SheafOfModules.castHom
        (fun d ↦ (RingedSite.sheafHomComplex (ringedSite Rc) K M).obj.X d) hnn' (op W)
        (RingedSite.compositionSection (ringedSite Rc) W p q n hn β γ) =
      RingedSite.compositionSection (ringedSite Rc) W p q n' hn' β γ :=
  RingedSite.castHom_compositionSection (ringedSite Rc) K L M p q n n' hn hn' hnn' W β γ

/-- The product on the cohomology of internal Hom complexes is associative. -/
theorem homologyMul_assoc
    (K L M N : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ)
    (i j k : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (x : ((RingedSite.sheafHomComplex (ringedSite Rc) M N).obj.homology i).val.obj V)
    (y : ((RingedSite.sheafHomComplex (ringedSite Rc) L M).obj.homology j).val.obj V)
    (z : ((RingedSite.sheafHomComplex (ringedSite Rc) K L).obj.homology k).val.obj V) :
    _root_.SheafOfModules.castHom
        (fun d ↦ (RingedSite.sheafHomComplex (ringedSite Rc) K N).obj.homology d)
        (add_assoc i j k) V
        ((homologyMul Rc K L N (i + j) k).app V
          ((homologyMul Rc L M N i j).app V x y) z) =
      (homologyMul Rc K M N i (j + k)).app V x ((homologyMul Rc K L M j k).app V y z) :=
  RingedSite.homologyMul_assoc (ringedSite Rc) K L M N i j k V x y z

/-! ### The unit -/

/-- The identity of `P` as a cocycle of degree zero of `SheafHom^•(P, P)`. -/
def oneCycle :
    _root_.SheafOfModules.unit (Tensor.ringSheaf.{u, u, u} Rc) ⟶ (endComplex Rc P).cycles 0 :=
  RingedSite.oneCycle (ringedSite Rc) P

/-- The value of `oneCycle` at the section `1` over `U` is the identity of `P|_U`. -/
theorem iCycles_oneCycle (U : (Opens ↥X)ᵒᵖ) :
    (((endComplex Rc P).iCycles 0).val.app U)
        ((oneCycle Rc P).val.app U (1 : (Tensor.ringSheaf.{u, u, u} Rc).obj.obj U)) =
      RingedSite.idSection (ringedSite Rc) P U.unop :=
  RingedSite.iCycles_oneCycle (ringedSite Rc) P U

/-- The class of the identity in `H⁰(SheafHom^•(P, P))`. -/
def homologyOne : ((endComplex Rc P).homology 0).sections :=
  RingedSite.homologyOne (ringedSite Rc) P

/-- The unit is the class of the identity cycle, on every object of the site. -/
theorem homologyOne_eval (U : (Opens ↥X)ᵒᵖ) :
    (homologyOne Rc P).val U =
      (((endComplex Rc P).homologyπ 0).val.app U)
        ((oneCycle Rc P).val.app U (1 : (Tensor.ringSheaf.{u, u, u} Rc).obj.obj U)) :=
  rfl

/-- The sheaf of graded algebras of the cohomology sheaves of `SheafHom^•(P, P)`, with composition
as multiplication and the class of the identity as unit. -/
def homologyGradedAlgebra : _root_.SheafOfModules.GradedAlgebra (structureSheaf Rc) :=
  RingedSite.homologyGradedAlgebra (ringedSite Rc) P

end Transport

end DCAG.SheafOfModules
