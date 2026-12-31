/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/Bounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.PerfectCoextension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.PolynomialExtension
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.CommutativeAlgebra.Ext.DerivedHomFiniteness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.MoreOnAlgebra.Devissage.DerivedHomCoproductsLargeUniverse
public import Preliminaries.MoreOnAlgebra.Dualizing.CoextendRestrictComparison.BoundedBelowCoherent
public import Preliminaries.MoreOnAlgebra.Dualizing.CoextendRestrictComparison.HomologyExt
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Boundedness and coherence of the algebraic upper shriek

Let `f : R → A` be a homomorphism of finite type of Noetherian rings and `p` a polynomial
presentation of `f`, with polynomial algebra `P`.  The upper shriek functor `f^!` of `p` takes
`D⁺(R)` into `D⁺(A)` and `D⁺_Coh(R)` into `D⁺_Coh(A)`.  If `f` is perfect, it takes `D⁻(R)`,
`D⁻_Coh(R)` and `Dᵇ_Coh(R)` into `D⁻(A)`, `D⁻_Coh(A)` and `Dᵇ_Coh(A)`.

## Main results

* `Dualizing.PolynomialPresentation.upperShriekFunctor_isBoundedBelow`: `D⁺`.
* `Dualizing.PolynomialPresentation.upperShriekFunctor_derivedCategoryBPlus`: `D⁺_Coh`.
* `Dualizing.PolynomialPresentation.upperShriekFunctor_isBoundedAbove`: `D⁻`, for `f` perfect.
* `Dualizing.PolynomialPresentation.upperShriekFunctor_derivedCategoryBMinus`: `D⁻_Coh`, for `f`
  perfect.
* `Dualizing.PolynomialPresentation.upperShriekFunctor_derivedCategoryBBounded`: `Dᵇ_Coh`, for `f`
  perfect.

## Implementation notes

That `f` is perfect is stated as perfectness of `A` as a `P`-module; the two are equivalent by
[Stacks, Tag 068Y].  Coherent modules over a Noetherian ring are the finite ones.

## References

* [Stacks Project, Tag 068Y](https://stacks.math.columbia.edu/tag/068Y)
* [Stacks Project, Tag 0BZK](https://stacks.math.columbia.edu/tag/0BZK)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

section BoundedBelow

/-- If `X` lies in degrees `≥ n`, so does `RHom_R(A, X)`. -/
theorem isGE_derivedHom_obj (g : R →+* A)
    (X : DerivedCategory (ModuleCat.{max v u} R)) (n : ℤ) (hX : X.IsGE n) :
    ((derivedHom.{u, v, u} g).obj X).IsGE n := by
  let F := ModuleCat.restrictScalars.{max v u} g
  let : Limits.PreservesFiniteLimits F := by
    constructor
    intro J _ _
    constructor
    intro G
    infer_instance
  let : Limits.PreservesFiniteColimits F := by
    constructor
    intro J _ _
    constructor
    intro G
    infer_instance
  let adj : F.mapDerivedCategory ⊣ derivedHom.{u, v, u} g :=
    Classical.choice (restrictScalarsDerived_adj_derivedHom.{u, v, u} g)
  let : X.IsGE n := hX
  change DerivedCategory.TStructure.t.IsGE ((derivedHom.{u, v, u} g).obj X) n
  rw [DerivedCategory.TStructure.t.isGE_iff_orthogonal (n - 1) n (by lia)]
  intro Y hom hY
  let : Y.IsLE (n - 1) := hY
  let : (F.mapDerivedCategory.obj Y).IsLE (n - 1) := mapDerivedCategory_isLE F Y (n - 1)
  apply (adj.homEquiv Y X).symm.injective
  simpa using DerivedCategory.TStructure.t.zero
    ((adj.homEquiv Y X).symm hom) (n - 1) n (by lia)

namespace PolynomialPresentation

/-- **The upper shriek functor of a polynomial presentation preserves `D⁺`.** -/
@[stacks 0BZK "part (1)"]
theorem upperShriekFunctor_isBoundedBelow (p : PolynomialPresentation f)
    {K : DerivedCategory (ModuleCat.{max v u} R)} (hK : DerivedCategoryB.IsBoundedBelow K) :
    DerivedCategoryB.IsBoundedBelow (p.upperShriekFunctor.{u, v}.obj K) := by
  obtain ⟨a, ha⟩ := p.derivedExtension_isBoundedBelow hK
  have hHom : ((derivedHom.{u, v, u} p.toRingHom).obj (p.derivedExtension.{u, v}.obj K)).IsGE a :=
    isGE_derivedHom_obj p.toRingHom _ a ((DerivedCategory.isGE_iff _ a).2 ha)
  rw [p.upperShriekFunctor_obj K]
  exact DerivedCategoryB.isBoundedBelow_shift (p.variableCount : ℤ)
    ⟨a, (DerivedCategory.isGE_iff _ a).1 hHom⟩

end PolynomialPresentation

end BoundedBelow

section Coherent

/-- If the cohomology modules of `X` are finite, so are those of its shifts. -/
private theorem finiteCohomology_shift {B : Type u} [CommRing B]
    {X : DerivedCategory (ModuleCat.{max v u} B)}
    (hX : ∀ i : ℤ, Module.Finite B
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) i).obj X)) (a : ℤ) :
    ∀ i : ℤ, Module.Finite B ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) i).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{max v u} B)) a).obj X)) := by
  intro i
  let F := DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) 0
  have e : (F.shift i).obj ((shiftFunctor (DerivedCategory (ModuleCat.{max v u} B)) a).obj X) ≅
      (F.shift (a + i)).obj X := (F.shiftIso a i (a + i) rfl).app X
  have : Module.Finite B ((F.shift (a + i)).obj X) := by
    rw [DerivedCategory.shift_homologyFunctor]
    exact hX (a + i)
  exact Module.Finite.equiv e.toLinearEquiv.symm

/-- `RHom_R(A, -)` preserves `D⁺_Coh` for a finite homomorphism of Noetherian rings. -/
private theorem derivedCategoryBPlus_derivedHom_obj [IsNoetherianRing R] [IsNoetherianRing A]
    (g : R →+* A) (hg : g.Finite) {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} R ↦ Module.Finite R M) K) :
    DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} A ↦ Module.Finite A M) ((derivedHom.{u, v, u} g).obj K) :=
  isBoundedBelowCoherent_obj_rightDerivedCoextendScalars g hg (derivedHom.{u, v, u} g)
    ((coextendScalarsToDerivedCategory.{u, v} g).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{max v u} R) (.up ℤ))) hK

namespace PolynomialPresentation

/-- **The upper shriek functor of a polynomial presentation of a homomorphism of Noetherian rings
preserves `D⁺_Coh`.** -/
@[stacks 0BZK "part (1)"]
theorem upperShriekFunctor_derivedCategoryBPlus [IsNoetherianRing R] [IsNoetherianRing A]
    (p : PolynomialPresentation f) {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} R ↦ Module.Finite R M) K) :
    DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} A ↦ Module.Finite A M)
      (p.upperShriekFunctor.{u, v}.obj K) := by
  have hHom := derivedCategoryBPlus_derivedHom_obj p.toRingHom p.finite_toRingHom
    (p.derivedExtension_derivedCategoryBPlus hK)
  rw [p.upperShriekFunctor_obj K]
  exact ⟨DerivedCategoryB.isBoundedBelow_shift _ hHom.1,
    finiteCohomology_shift hHom.2 (p.variableCount : ℤ)⟩

end PolynomialPresentation

end Coherent

section Perfect

namespace PolynomialPresentation

/-- If `A` is perfect over `P`, then so is its lift to a larger universe, in degree zero. -/
private theorem isPerfect_singleFunctor_uLift (p : PolynomialPresentation f)
    (hperf : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := p.Poly) A) :
    DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{max v u} p.Poly) 0).obj
        ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{v} A))))) := by
  let : Module p.Poly A := Module.compHom A p.toRingHom
  change DCAG.Perfect.IsPerfectModule (R := p.Poly) (ULift.{v} A)
  exact DCAG.Perfect.isPerfectModule_ulift.{u, v} A hperf

/-- If `K` is bounded above, then `K ⊗_R^L P` is in `D⁻(P)`. -/
private theorem minus_derivedExtension
    (p : PolynomialPresentation f) {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.IsBoundedAbove K) :
    (DerivedCategory.TStructure.t (C := ModuleCat.{max v u} p.Poly)).minus
      (p.derivedExtension.{u, v}.obj K) := by
  obtain ⟨b, hb⟩ := p.derivedExtension_isBoundedAbove.{u, v} hK
  exact ⟨b, (DerivedCategory.isLE_iff _ b).2 hb⟩

/-- **The upper shriek functor of a polynomial presentation preserves `D⁻` if `A` is perfect over
`P`.** -/
theorem upperShriekFunctor_isBoundedAbove
    (p : PolynomialPresentation f)
    (hperf : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := p.Poly) A)
    {K : DerivedCategory (ModuleCat.{max v u} R)} (hK : DerivedCategoryB.IsBoundedAbove K) :
    DerivedCategoryB.IsBoundedAbove (p.upperShriekFunctor.{u, v}.obj K) := by
  have hminus := p.minus_derivedExtension.{u, v} hK
  obtain ⟨b, hb⟩ := derivedCoextendScalars_mem_minus.{u, v} p.toRingHom
    (p.isPerfect_singleFunctor_uLift.{u, v} hperf) _ hminus
  rw [p.upperShriekFunctor_obj K]
  exact DerivedCategoryB.isBoundedAbove_shift (p.variableCount : ℤ)
    ⟨b, fun i hi ↦ (DerivedCategory.isLE_iff _ b).mp hb i hi⟩

/-- **The upper shriek functor of a polynomial presentation of a homomorphism of Noetherian rings
preserves `D⁻_Coh` if `A` is perfect over `P`.** -/
theorem upperShriekFunctor_derivedCategoryBMinus [IsNoetherianRing R]
    (p : PolynomialPresentation f)
    (hperf : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := p.Poly) A)
    {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.derivedCategoryBMinus
      (fun M : ModuleCat.{max v u} R ↦ Module.Finite R M) K) :
    DerivedCategoryB.derivedCategoryBMinus
      (fun M : ModuleCat.{max v u} A ↦ Module.Finite A M)
      (p.upperShriekFunctor.{u, v}.obj K) := by
  have hHom := derivedCoextendScalars_finiteCohomology.{u, v} p.toRingHom
    (p.isPerfect_singleFunctor_uLift.{u, v} hperf) _ (p.minus_derivedExtension.{u, v} hK.1)
    (p.derivedExtension_derivedCategoryBMinus.{u, v} hK).2
  refine ⟨p.upperShriekFunctor_isBoundedAbove.{u, v} hperf hK.1, ?_⟩
  rw [p.upperShriekFunctor_obj K]
  exact finiteCohomology_shift hHom (p.variableCount : ℤ)

/-- **The upper shriek functor of a polynomial presentation of a homomorphism of Noetherian rings
preserves `Dᵇ_Coh` if `A` is perfect over `P`.** -/
theorem upperShriekFunctor_derivedCategoryBBounded [IsNoetherianRing R] [IsNoetherianRing A]
    (p : PolynomialPresentation f)
    (hperf : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := p.Poly) A)
    {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.derivedCategoryBBounded
      (fun M : ModuleCat.{max v u} R ↦ Module.Finite R M) K) :
    DerivedCategoryB.derivedCategoryBBounded
      (fun M : ModuleCat.{max v u} A ↦ Module.Finite A M)
      (p.upperShriekFunctor.{u, v}.obj K) :=
  ⟨⟨p.upperShriekFunctor_isBoundedBelow.{u, v} hK.1.1,
      (p.upperShriekFunctor_derivedCategoryBMinus.{u, v} hperf ⟨hK.1.2, hK.2⟩).1⟩,
    (p.upperShriekFunctor_derivedCategoryBPlus.{u, v} ⟨hK.1.1, hK.2⟩).2⟩

end PolynomialPresentation

end Perfect

end Dualizing

end
