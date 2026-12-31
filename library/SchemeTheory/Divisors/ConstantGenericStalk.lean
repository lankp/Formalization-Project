/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ConstantGenericStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.SheavesOnSpaces.Sheaf.Constant

/-!
# Constant sheaves on the stalk at the generic point

Let `F` be a sheaf of modules on an integral scheme with generic point `η`.

## Main definitions

* `AlgebraicGeometry.constantGenericStalkModuleSheaf`: the constant sheaf with value `F_η`, a sheaf
  of modules over the constant sheaf of rings on the function field.
* `AlgebraicGeometry.constantGenericStalkModuleSection`: the constant section given by an element
  of `F_η`.

## Main results

* `AlgebraicGeometry.exists_eq_constantSheafOnSpace_section`: each section over a nonempty open is
  constant.

## Main definitions

* `AlgebraicGeometry.constantSheafOnSpaceSectionRingEquiv`: the sections of the constant sheaf of
  rings over a nonempty open are its value.

## References

* [Stacks Project, Tag 01X5](https://stacks.math.columbia.edu/tag/01X5)
* [Stacks Project, Tag 006W](https://stacks.math.columbia.edu/tag/006W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Sections of a constant sheaf of rings on an integral scheme -/

/-- A section on an integral scheme which locally agrees, near every point, with a section from a
compatible family `c`, with `c` injective on germs at the generic point, is itself from `c`. -/
private theorem exists_eq_of_germ_eq_generic {X : Scheme.{u}} [IsIntegral X]
    {A : Type*} [Category.{u} A] {FC : A → A → Type*} {CC : A → Type u}
    [∀ X Y : A, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} A FC]
    [HasLimits A] [HasColimits A] [PreservesLimits (forget A)]
    [PreservesFilteredColimits (forget A)]
    [(forget A).ReflectsIsomorphisms]
    {S : TopCat.Presheaf A X} (hS : S.IsSheaf) {ι : Type*}
    (c : ∀ V : X.Opens, ι → ToType (S.obj (op V)))
    (hres : ∀ {U V : X.Opens} (h : V ≤ U) (a : ι),
      ConcreteCategory.hom (S.map (homOfLE h).op) (c U a) = c V a)
    (hinj : ∀ {V W : X.Opens} (hV : genericPoint X ∈ V) (hW : genericPoint X ∈ W) (a b : ι),
      S.germ V _ hV (c V a) = S.germ W _ hW (c W b) → a = b)
    {U : X.Opens} (hU : Nonempty U) (s : ToType (S.obj (op U)))
    (hloc : ∀ (x : X) (hx : x ∈ U), ∃ (V : X.Opens) (_ : V ≤ U) (hV : x ∈ V) (a : ι),
      S.germ U x hx s = S.germ V x hV (c V a)) :
    ∃ a : ι, s = c U a := by
  have hmem : ∀ (V : X.Opens) {x : X}, x ∈ V → genericPoint X ∈ V := fun V x hx ↦
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).2 ⟨x, ⟨Set.mem_univ _, hx⟩⟩
  obtain ⟨x₀, hx₀⟩ := hU
  have hηU := hmem U hx₀
  obtain ⟨Vη, -, hVηgen, aη, hgeneric⟩ := hloc _ hηU
  refine ⟨aη, hS.section_ext fun x hx ↦ ?_⟩
  obtain ⟨V, hVU, hV, a, ha⟩ := hloc x hx
  have hVη := hmem V hV
  have hspec := congrArg (ConcreteCategory.hom (S.stalkSpecializes
    (genericPoint_specializes x))) ha
  have hspec' : S.germ U _ hηU s = S.germ V _ hVη (c V a) := by
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      TopCat.Presheaf.germ_stalkSpecializes, TopCat.Presheaf.germ_stalkSpecializes] at hspec
  obtain rfl := hinj hVηgen hVη aη a (hgeneric.symm.trans hspec')
  obtain ⟨W, hW, iWU, iWU', heq⟩ := TopCat.Presheaf.germ_eq S x hx hx s (c U aη)
    (ha.trans (by rw [← hres hVU, TopCat.Presheaf.germ_res_apply]))
  exact ⟨W, iWU.le, hW, by rwa [Subsingleton.elim iWU iWU'] at heq⟩

section ConstantRingSheaf

variable (X : Scheme.{u}) [IsIntegral X] (A : CommRingCat.{u})

omit [IsIntegral X] in
/-- Near any point, a section of the constant sheaf with value `A` agrees with the constant
section of an element of `A`. -/
private theorem exists_germ_eq_constantSheafOnSpace_section (U : X.Opens)
    (s : (constantSheafOnSpace X CommRingCat.{u} A).obj.obj (op U)) {x : X} (hx : x ∈ U) :
    ∃ (V : X.Opens) (_ : V ≤ U) (hV : x ∈ V) (a : A),
      TopCat.Presheaf.germ (constantSheafOnSpace X CommRingCat.{u} A).obj U x hx s =
        TopCat.Presheaf.germ (constantSheafOnSpace X CommRingCat.{u} A).obj V x hV
          (((toSheafify (Opens.grothendieckTopology X)
            ((Functor.const (Opens X)ᵒᵖ).obj A)).app (op V)).hom a) := by
  let P : (Opens X)ᵒᵖ ⥤ CommRingCat.{u} := (Functor.const (Opens X)ᵒᵖ).obj A
  let α : P ⟶ (constantSheafOnSpace X CommRingCat.{u} A).obj :=
    toSheafify (Opens.grothendieckTopology X) P
  have : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map α) := by
    dsimp [α, P]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      x CommRingCat.{u} ((Functor.const (Opens X)ᵒᵖ).obj A)
  let ex := asIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map α)
  let tx := TopCat.Presheaf.germ (constantSheafOnSpace X CommRingCat.{u} A).obj U x hx s
  obtain ⟨V, hVU, hV, a, ha⟩ := TopCat.Presheaf.exists_le_germ_eq P (ex.inv tx) hx
  refine ⟨V, hVU, hV, a, ?_⟩
  have hh := congrArg (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor
    CommRingCat.{u} x).map α)) ha
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hh
  exact (hh.trans (ex.inv_hom_id_apply tx)).symm

omit [IsIntegral X] in
/-- Two constant sections of the constant sheaf with value `A` with the same germ at a point
come from the same element of `A`. -/
private theorem constantSheafOnSpace_germ_injective {x : X} {V W : X.Opens} (hV : x ∈ V)
    (hW : x ∈ W) {a b : A}
    (hab : TopCat.Presheaf.germ (constantSheafOnSpace X CommRingCat.{u} A).obj V x hV
        (((toSheafify (Opens.grothendieckTopology X)
          ((Functor.const (Opens X)ᵒᵖ).obj A)).app (op V)).hom a) =
      TopCat.Presheaf.germ (constantSheafOnSpace X CommRingCat.{u} A).obj W x hW
        (((toSheafify (Opens.grothendieckTopology X)
          ((Functor.const (Opens X)ᵒᵖ).obj A)).app (op W)).hom b)) : a = b := by
  let P : (Opens X)ᵒᵖ ⥤ CommRingCat.{u} := (Functor.const (Opens X)ᵒᵖ).obj A
  let α : P ⟶ (constantSheafOnSpace X CommRingCat.{u} A).obj :=
    toSheafify (Opens.grothendieckTopology X) P
  have : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map α) := by
    dsimp [α, P]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      x CommRingCat.{u} ((Functor.const (Opens X)ᵒᵖ).obj A)
  obtain ⟨T, hT, iTV, iTW, heq⟩ := TopCat.Presheaf.germ_eq P x hV hW a b
    ((ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map α)).1 (by
        rwa [TopCat.Presheaf.stalkFunctor_map_germ_apply,
          TopCat.Presheaf.stalkFunctor_map_germ_apply]))
  simpa [P] using heq

/-- On an integral scheme, a section of the constant sheaf with value `A` over a nonempty open
set is the constant section of an element of `A`. -/
theorem exists_eq_constantSheafOnSpace_section
    (U : X.Opens) (hU : Nonempty U)
    (s : (constantSheafOnSpace X CommRingCat.{u} A).obj.obj (op U)) :
    ∃ a : A, s = ((toSheafify (Opens.grothendieckTopology X)
      ((Functor.const (Opens X)ᵒᵖ).obj A)).app (op U)).hom a := by
  exact exists_eq_of_germ_eq_generic (constantSheafOnSpace X CommRingCat.{u} A).property
    (fun V a ↦ ((toSheafify (Opens.grothendieckTopology X)
      ((Functor.const (Opens X)ᵒᵖ).obj A)).app (op V)).hom a)
    (fun h a ↦ ((toSheafify (Opens.grothendieckTopology X)
      ((Functor.const (Opens X)ᵒᵖ).obj A)).naturality_apply (homOfLE h).op a).symm)
    (fun hV hW a b hab ↦ constantSheafOnSpace_germ_injective X A hV hW hab) hU s
    (fun _ hx ↦ exists_germ_eq_constantSheafOnSpace_section X A U s hx)

/-- On an integral scheme the sections of the constant sheaf with value `A` over a nonempty
open set are the ring `A` itself, through the constant-section map. -/
def constantSheafOnSpaceSectionRingEquiv (U : X.Opens) (hU : Nonempty U) :
    A ≃+* (constantSheafOnSpace X CommRingCat.{u} A).obj.obj (op U) := by
  classical
  let P : (Opens X)ᵒᵖ ⥤ CommRingCat.{u} := (Functor.const (Opens X)ᵒᵖ).obj A
  let α : P ⟶ (constantSheafOnSpace X CommRingCat.{u} A).obj :=
    toSheafify (Opens.grothendieckTopology X) P
  let η : X := genericPoint X
  have hηU : η ∈ U := by
    rcases hU with ⟨x, hx⟩
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, ⟨Set.mem_univ _, hx⟩⟩
  have hsurj : Function.Surjective ((α.app (op U)).hom) := fun s ↦
    (exists_eq_constantSheafOnSpace_section X A U hU s).imp fun _ ha ↦ ha.symm
  have hinj : Function.Injective ((α.app (op U)).hom) := by
    intro a b hab
    have hstalk :
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} η).map α).hom
            (TopCat.Presheaf.germ P U η hηU a) =
          ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} η).map α).hom
            (TopCat.Presheaf.germ P U η hηU b) := by
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
        TopCat.Presheaf.stalkFunctor_map_germ_apply]
      exact congrArg (fun s ↦ TopCat.Presheaf.germ
        (constantSheafOnSpace X CommRingCat.{u} A).obj U η hηU s) hab
    have hαη : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} η).map α) := by
      dsimp [α, P]
      exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso η CommRingCat.{u}
        ((Functor.const (Opens X)ᵒᵖ).obj A)
    obtain ⟨T, hT, iTU, iTU', heq⟩ := TopCat.Presheaf.germ_eq P η hηU hηU a b
      ((ConcreteCategory.bijective_of_isIso
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} η).map α)).1 hstalk)
    simpa [P] using heq
  exact RingEquiv.ofBijective ((α.app (op U)).hom) ⟨hinj, hsurj⟩

end ConstantRingSheaf

/-! ### The constant sheaf of modules on the stalk at the generic point -/

/-- The constant sheaf of modules on the stalk of `F` at the generic point, over the constant
sheaf of rings on the function field. -/
def constantGenericStalkModuleSheaf (X : Scheme.{u}) [IsIntegral X] (F : X.Modules) :
    SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf
      (C := Opens X) (J := Opens.grothendieckTopology X)
      (constantSheafOnSpace X CommRingCat.{u} X.functionField)) := by
  let O : TopCat.Presheaf CommRingCat.{u} X :=
    (Functor.const (Opens X)ᵒᵖ).obj X.functionField
  let S := constantSheafOnSpace X CommRingCat.{u} X.functionField
  let α : O ⟶ S.obj := toSheafify (Opens.grothendieckTopology X) O
  letI : Module X.functionField (F.presheaf.stalk (genericPoint X)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (genericPoint X)
  let M : PresheafOfModules.{u} (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf O) :=
    DCAG.AssociatedSheaf.constantModulePresheaf X.toRingedSpace
      (ModuleCat.of X.functionField (F.presheaf.stalk (genericPoint X)))
  exact (PresheafOfModules.sheafification
    (𝟙 (DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
      (J := Opens.grothendieckTopology X) S).obj)).obj
        ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings α).obj M)

/-- The constant section of `constantGenericStalkModuleSheaf` determined by an element of the
stalk at the generic point. -/
def constantGenericStalkModuleSection (X : Scheme.{u}) [IsIntegral X] (F : X.Modules)
    (U : X.Opens) (m : F.presheaf.stalk (genericPoint X)) :
    (constantGenericStalkModuleSheaf X F).val.obj (op U) := by
  let O : TopCat.Presheaf CommRingCat.{u} X :=
    (Functor.const (Opens X)ᵒᵖ).obj X.functionField
  let S := constantSheafOnSpace X CommRingCat.{u} X.functionField
  let α : O ⟶ S.obj := toSheafify (Opens.grothendieckTopology X) O
  letI : Module X.functionField (F.presheaf.stalk (genericPoint X)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (genericPoint X)
  let M : PresheafOfModules.{u} (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf O) :=
    DCAG.AssociatedSheaf.constantModulePresheaf X.toRingedSpace
      (ModuleCat.of X.functionField (F.presheaf.stalk (genericPoint X)))
  letI : Algebra X.functionField (S.obj.obj (op U)) :=
    (α.app (op U)).hom.toAlgebra
  exact ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
      (J := Opens.grothendieckTopology X) S).obj)).unit.app
        ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings α).obj M)).app (op U)
          (1 ⊗ₜ[X.functionField] m)

end AlgebraicGeometry

end
