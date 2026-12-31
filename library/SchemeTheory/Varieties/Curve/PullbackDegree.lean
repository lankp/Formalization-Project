/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/PullbackDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.CurveTensorEulerUnit.IntegralDevissage
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FunctionFieldDegree
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Reduced
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import SchemeTheory.Varieties.EulerChar.ProperVanishing

/-!
# The degree of a pullback along a nonconstant morphism of proper curves

Let `f : X ⟶ Y` be a nonconstant morphism of proper curves over a field `k`, and let `ℰ` be a
finite locally free `𝒪_Y`-module of constant rank. Then `f` is finite and dominant, and

`deg(f^*ℰ) = deg(X/Y) · deg(ℰ)`,

where `deg(X/Y) = [R(X) : R(Y)]` is the degree of the extension of function fields and the degree
of a module is its Euler characteristic minus its rank times that of the structure sheaf.

## Main results

* `AlgebraicGeometry.map_genericPoint_of_not_constant`: a nonconstant morphism of curves maps the
  generic point to the generic point.
* `AlgebraicGeometry.isDominant_of_not_constant`: a nonconstant morphism of curves is dominant.
* `AlgebraicGeometry.preimage_genericPoint_of_not_constant`: the fiber of a nonconstant morphism of
  proper curves over the generic point is the generic point.
* `AlgebraicGeometry.isFinite_of_not_constant`: a nonconstant morphism of proper curves is finite.
* `AlgebraicGeometry.finrank_stalk_genericPoint_eq_degreeOver`: the degree `deg(X/Y)` as a
  dimension of stalks at the generic points.
* `AlgebraicGeometry.fiberRank_pushforward_unit_genericPoint_eq_degreeOver`: the rank of `f_*𝒪_X`
  at the generic point of `Y` is `deg(X/Y)`.
* `AlgebraicGeometry.curveDegree_pullback_eq_degreeOver_mul`: the degree of a pullback.

## References

* [Stacks Project, Tag 0AYZ](https://stacks.math.columbia.edu/tag/0AYZ)
* [Stacks Project, Tag 02NY](https://stacks.math.columbia.edu/tag/02NY)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0AYV](https://stacks.math.columbia.edu/tag/0AYV)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.BirationalCurveFinite
open DCAG.AlgebraicGeometry.ComponentDegrees
open DCAG.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct

universe u

/-- The tensor product of two sheaves of modules on the scheme `X`. -/
local macro:70 E:term:70 " ⊗ₘ[" X:term "] " F:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨(AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.presheaf,
      (AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.IsSheaf⟩).obj $E).obj $F)

namespace AlgebraicGeometry

/-! ### Nonconstancy -/

/-- A morphism of curves over a field `k`, commuting with the structure morphisms, is locally of
finite type. -/
theorem locallyOfFiniteType_of_isCurve_comp (k : Type u) [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k)) [IsCurve k πX] [IsCurve k πY]
    (f : X ⟶ Y) (hf : f ≫ πY = πX) : LocallyOfFiniteType f :=
  have : LocallyOfFiniteType (f ≫ πY) := hf ▸ inferInstance
  locallyOfFiniteType_of_comp f πY

/-- On a curve over a field, every point other than the generic point is closed. -/
private theorem isClosed_singleton_of_ne_genericPoint (k : Type u) [Field k] {X : Scheme.{u}}
    (πX : X ⟶ Spec (.of k)) [IsCurve k πX] {x : X} (hx : x ≠ genericPoint (X : Type u)) :
    IsClosed ({x} : Set X) :=
  isClosed_singleton_of_notMem_genericPointsOne
    (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := πX))) (by
      rw [genericPointsOne_eq_singleton X (IsCurve.topologicalKrullDim_eq_one (f := πX))]
      simpa using hx)

/-- A nonconstant morphism of curves over a field carries the generic point to the generic point. -/
theorem map_genericPoint_of_not_constant (k : Type u) [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k)) [IsCurve k πX] [IsCurve k πY]
    (f : X ⟶ Y) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y) :
    f.base (genericPoint (X : Type u)) = genericPoint (Y : Type u) := by
  by_contra hne
  have hclosed : IsClosed ({f.base (genericPoint (X : Type u))} : Set Y) :=
    isClosed_singleton_of_ne_genericPoint k πY hne
  refine hnc ⟨f.base (genericPoint (X : Type u)), fun z ↦ ?_⟩
  exact Set.mem_singleton_iff.mp
    (((genericPoint_specializes z).map f.continuous).mem_closed hclosed rfl)

/-- A nonconstant morphism of curves over a field is dominant. -/
theorem isDominant_of_not_constant (k : Type u) [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k)) [IsCurve k πX] [IsCurve k πY]
    (f : X ⟶ Y) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y) : IsDominant f := by
  have hgen := map_genericPoint_of_not_constant k πX πY f hnc
  have hsub : ({genericPoint (Y : Type u)} : Set Y) ⊆ Set.range f.base := by
    rw [Set.singleton_subset_iff, ← hgen]
    exact Set.mem_range_self _
  exact ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono hsub)
    (genericPoint_closure (α := (Y : Type u))))⟩

/-- The fiber of a nonconstant morphism of proper curves over the generic point of the target is the
generic point of the source. -/
theorem preimage_genericPoint_of_not_constant (k : Type u) [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k)) [IsCurve k πX] [IsCurve k πY]
    [IsProper πX] [IsProper πY] (f : X ⟶ Y) (hf : f ≫ πY = πX)
    (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y) :
    f.base ⁻¹' ({genericPoint (Y : Type u)} : Set Y) = {genericPoint (X : Type u)} := by
  have : IsProper f := isProper_of_comp_eq hf
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · by_contra hzne
    have hzclosed : IsClosed ({z} : Set X) := isClosed_singleton_of_ne_genericPoint k πX hzne
    have himage : IsClosed ({genericPoint (Y : Type u)} : Set Y) := by
      have h := f.isClosedMap _ hzclosed
      rwa [Set.image_singleton, Set.mem_singleton_iff.mp hz] at h
    have hone : topologicalKrullDim (closure ({genericPoint (Y : Type u)} : Set Y)) = 1 :=
      (mem_genericPointsOne_iff.mp (genericPoint_mem_genericPointsOne Y
        (IsCurve.topologicalKrullDim_eq_one (f := πY)))).2
    rw [himage.closure_eq] at hone
    have hzero : topologicalKrullDim ({genericPoint (Y : Type u)} : Set Y) ≤ 0 :=
      topologicalKrullDim_zero_of_discreteTopology _
    rw [hone] at hzero
    norm_num at hzero
  · simpa using map_genericPoint_of_not_constant k πX πY f hnc

/-- A nonconstant morphism of proper curves over a field is finite. -/
theorem isFinite_of_not_constant (k : Type u) [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k)) [IsCurve k πX] [IsCurve k πY]
    [IsProper πX] [IsProper πY] (f : X ⟶ Y) (hf : f ≫ πY = πX)
    (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y) : IsFinite f := by
  have hbij : Set.BijOn f.base (genericPointsOne X) (genericPointsOne Y) := by
    rw [genericPointsOne_eq_singleton X (IsCurve.topologicalKrullDim_eq_one (f := πX)),
      genericPointsOne_eq_singleton Y (IsCurve.topologicalKrullDim_eq_one (f := πY))]
    exact Set.bijOn_singleton.mpr (map_genericPoint_of_not_constant k πX πY f hnc)
  exact isFinite_of_bijOn_genericPointsOne k πX πY
    (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := πX)))
    (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := πY))) f hf hbij

/-! ### The rank of `f_*𝒪_X` at the generic point -/

/-- Let `F` be a module on a scheme `Z` and let `z` be a point whose local ring is a field. The rank
of the fiber of `F` at `z` is the dimension of the stalk of `F` at `z` over the local ring. -/
theorem fiberRank_eq_finrank_stalk_of_isField {Z : Scheme.{u}} (F : Z.Modules) (z : Z)
    (h : IsField (Z.presheaf.stalk z)) :
    let : Module (Z.presheaf.stalk z) (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf z) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := Z.presheaf) F.val z
    Scheme.Modules.fiberRank F z =
      Module.finrank (Z.presheaf.stalk z)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf z) := by
  let : Module (Z.presheaf.stalk z)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf z) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Z.presheaf) F.val z
  let : Module (Z.presheaf.stalk z) (F.presheaf.stalk z) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Z.presheaf) F.val z
  let : Algebra (Z.presheaf.stalk z) (Z.residueField z) := (Z.residue z).hom.toAlgebra
  let : Field (Z.presheaf.stalk z) := h.toField
  have : Module.Free (Z.presheaf.stalk z)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf z) :=
    Module.Free.of_divisionRing _ _
  have : Module.Free (Z.presheaf.stalk z) (F.presheaf.stalk z) :=
    Module.Free.of_divisionRing _ _
  exact Module.finrank_baseChange

/-- **The local ring of an integral scheme at its generic point is a field.** -/
@[ega "I 8.2.1" "partial", ega "IV 8.1.2" "partial"]
theorem isField_stalk_genericPoint (Z : Scheme.{u}) [IsIntegral Z] :
    IsField (Z.presheaf.stalk (genericPoint (Z : Type u))) :=
  isField_stalk_of_closure_mem_irreducibleComponents Z _
    (by simp [irreducibleComponents_eq_singleton])

/-- For `h : g.base z = w`, the dimension of the stalk of `Z` at `z` over the stalk of `W` at
`g.base z` equals its dimension over the stalk of `W` at `w`, the module structures being given by
the stalk map of `g` after the isomorphism of stalks that `h` gives. -/
private theorem finrank_compHom_transport {Z W : Scheme.{u}} (g : Z ⟶ W) (z : Z) {w : W}
    (h : g.base z = w) :
    let : Module (W.presheaf.stalk (g.base z)) (Z.presheaf.stalk z) :=
      Module.compHom _ (g.stalkMap z).hom
    let : Algebra (W.presheaf.stalk w) (Z.presheaf.stalk z) :=
      (W.presheaf.stalkSpecializes (specializes_of_eq h) ≫ g.stalkMap z).hom.toAlgebra
    Module.finrank (W.presheaf.stalk (g.base z)) (Z.presheaf.stalk z) =
      Module.finrank (W.presheaf.stalk w) (Z.presheaf.stalk z) := by
  cases h
  generalize hφ : W.presheaf.stalkSpecializes (specializes_of_eq rfl) ≫ g.stalkMap z = φ
  obtain rfl : g.stalkMap z = φ :=
    ((congrArg (· ≫ g.stalkMap z) (TopCat.Presheaf.stalkSpecializes_refl _ _)).trans
      (Category.id_comp _)).symm.trans hφ
  rfl

/-- Let `g : Z ⟶ W` be a dominant morphism locally of finite type of integral schemes that maps the
generic point of `Z` to the generic point of `W`. The dimension of the stalk of `𝒪_Z` at the generic
point over the stalk of `𝒪_W` at its image is the degree `[R(Z) : R(W)]`. -/
theorem finrank_stalk_genericPoint_eq_degreeOver {Z W : Scheme.{u}} (g : Z ⟶ W)
    [IsIntegral Z] [IsIntegral W] [LocallyOfFiniteType g] [IsDominant g]
    (hgen : g.base (genericPoint (Z : Type u)) = genericPoint (W : Type u)) :
    let : Module (W.presheaf.stalk (g.base (genericPoint (Z : Type u))))
        (Z.presheaf.stalk (genericPoint (Z : Type u))) :=
      Module.compHom _ (g.stalkMap (genericPoint (Z : Type u))).hom
    Module.finrank (W.presheaf.stalk (g.base (genericPoint (Z : Type u))))
        (Z.presheaf.stalk (genericPoint (Z : Type u))) = degreeOver g := by
  let : Algebra W.functionField Z.functionField := g.functionFieldMap.hom.toAlgebra
  rw [degreeOver_eq_finrank g rfl]
  exact finrank_compHom_transport g (genericPoint (Z : Type u)) hgen

/-- The stalk of the module `𝒪_X` at `x` and the local ring of `X` at `x` have the same dimension
over the local ring at the image of `x`. -/
private theorem finrank_stalk_unit_eq_finrank_stalk {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    let : Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) (SheafOfModules.unit X.ringCatSheaf).val x
    let : Module (Y.presheaf.stalk (f.base x)) (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :=
      Module.compHom _ (f.stalkMap x).hom
    let : Module (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    Module.finrank (Y.presheaf.stalk (f.base x)) (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) =
      Module.finrank (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) := by
  intro _ _ _
  let : Module (X.presheaf.stalk x) ((DCAG.Divisors.structureModule X).presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) (DCAG.Divisors.structureModule X).val x
  let : Module (Y.presheaf.stalk (f.base x))
      ((DCAG.Divisors.structureModule X).presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  let e := (DCAG.Divisors.unitStalkLinearEquiv (X := X) x).symm
  exact LinearEquiv.finrank_eq
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun a m ↦ e.map_smul ((f.stalkMap x).hom a) m
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

/-- Let `f : X ⟶ Y` be finite with `x` the only point over `f(x)`, and let the local ring at `f(x)`
be a field. Then the rank of `f_*𝒪_X` at `f(x)` is the dimension of the local ring at `x` over the
local ring at `f(x)`. -/
private theorem fiberRank_pushforward_unit_eq_finrank_stalk {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (x : X) (hx : f.base ⁻¹' ({f.base x} : Set Y) = {x})
    (hY : IsField (Y.presheaf.stalk (f.base x))) :
    let : Module (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    Scheme.Modules.fiberRank
        ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) (f.base x) =
      Module.finrank (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) := by
  intro _
  let : Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u})
      (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) (SheafOfModules.unit X.ringCatSheaf).val x
  let : Module (Y.presheaf.stalk (f.base x)) (TopCat.Presheaf.stalk (C := Ab.{u})
      (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :=
    Module.compHom _ (f.stalkMap x).hom
  let : Module (Y.presheaf.stalk (f.base x)) (TopCat.Presheaf.stalk (C := Ab.{u})
      ((Scheme.Modules.pushforward f).obj
        (SheafOfModules.unit X.ringCatSheaf)).val.presheaf (f.base x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Y.presheaf)
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)).val (f.base x)
  obtain ⟨e⟩ := AlgebraicGeometry.stalk_isomorphic_pushforward_of_finite_singleton_fiber f x hx
    (SheafOfModules.unit X.ringCatSheaf)
  have h := fiberRank_eq_finrank_stalk_of_isField
    ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) (f.base x) hY
  exact h.trans ((LinearEquiv.finrank_eq e.toLinearEquiv).symm.trans
    (finrank_stalk_unit_eq_finrank_stalk f x))

/-- The rank of `f_*𝒪_X` at the generic point of `Y` is the degree `[R(X) : R(Y)]` for a finite
dominant morphism `f : X ⟶ Y` of integral schemes whose fiber over the generic point of `Y` is the
generic point of `X`. -/
theorem fiberRank_pushforward_unit_genericPoint_eq_degreeOver_of_isFinite {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsFinite f] [LocallyOfFiniteType f]
    [IsDominant f] (hgen : f.base (genericPoint (X : Type u)) = genericPoint (Y : Type u))
    (hpre : f.base ⁻¹' ({genericPoint (Y : Type u)} : Set Y) = {genericPoint (X : Type u)}) :
    Scheme.Modules.fiberRank
        ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
        (genericPoint (Y : Type u)) = degreeOver f := by
  have hY : IsField (Y.presheaf.stalk (f.base (genericPoint (X : Type u)))) := by
    rw [hgen]
    exact isField_stalk_of_closure_mem_irreducibleComponents Y _
      (by simp [irreducibleComponents_eq_singleton])
  rw [← hgen]
  exact (fiberRank_pushforward_unit_eq_finrank_stalk f _ (by rwa [hgen]) hY).trans
    (finrank_stalk_genericPoint_eq_degreeOver f hgen)

/-- The rank of `f_*𝒪_X` at the generic point of `Y` is the degree `[R(X) : R(Y)]` for a nonconstant
morphism `f : X ⟶ Y` of proper curves over a field. -/
theorem fiberRank_pushforward_unit_genericPoint_eq_degreeOver (k : Type u) [Field k]
    {X Y : Scheme.{u}} (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k))
    [IsCurve k πX] [IsCurve k πY] [IsProper πX] [IsProper πY]
    (f : X ⟶ Y) (hf : f ≫ πY = πX) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y) :
    Scheme.Modules.fiberRank
        ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
        (genericPoint (Y : Type u)) =
      @degreeOver X Y f _ _ (locallyOfFiniteType_of_isCurve_comp k πX πY f hf)
        (isDominant_of_not_constant k πX πY f hnc) :=
  have : IsFinite f := isFinite_of_not_constant k πX πY f hf hnc
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_isCurve_comp k πX πY f hf
  have : IsDominant f := isDominant_of_not_constant k πX πY f hnc
  fiberRank_pushforward_unit_genericPoint_eq_degreeOver_of_isFinite f
    (map_genericPoint_of_not_constant k πX πY f hnc)
    (preimage_genericPoint_of_not_constant k πX πY f hf hnc)

/-! ### The degree formula -/

/-- For a finite morphism `f : X ⟶ Y` of schemes proper over a field and `ℰ` finite locally free,
`χ(Y, ℰ ⊗ f_*𝒪_X) = χ(X, f^*ℰ)`. -/
private theorem eulerCharacteristic_tensorSheaf_pushforward_unit (k : Type u) [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] (πY : Y ⟶ Spec (.of k)) [IsProper πY]
    [IsProper (f ≫ πY)] [IsLocallyNoetherian Y] (E : Y.Modules)
    (hE : SheafOfModules.IsCoherent E)
    (hQ : SheafOfModules.IsCoherent ((Scheme.Modules.pullback f).obj E))
    (hP : SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)))
    (hT : SheafOfModules.IsCoherent
      (E ⊗ₘ[Y] ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)))) :
    @eulerCharacteristic k _ Y πY _
        (E ⊗ₘ[Y] ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))) hT =
      eulerCharacteristic k (f ≫ πY) ((Scheme.Modules.pullback f).obj E) := by
  have hUqc : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent := inferInstance
  have hEqc : E.IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ E hE
  have hQqc : ((Scheme.Modules.pullback f).obj E).IsQuasicoherent :=
    @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ _ hQ
  have hPQ : SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj E)) :=
    DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite f _
  have hPE := @SheafOfModules.tensorSheaf_isCoherent Y.toRingedSpace _ E hP hE
  have e := DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaIsoOfQuasicoherent f
      (SheafOfModules.unit X.ringCatSheaf) E hUqc hEqc ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (SheafOfModules.tensorSheafUnitLeftIso X.toRingedSpace ((Scheme.Modules.pullback f).obj E))
  exact (eulerCharacteristic_tensorSheaf_comm k πY E _).trans
    ((@eulerCharacteristic_eq_of_iso k _ Y πY _ _ _ hPE hPQ e).trans
      (eulerCharacteristic_pushforward_of_isAffineHom k f πY _ hQ hPQ))

/-- For a finite morphism `f : X ⟶ Y` to a proper curve over a field, `X` proper over the field, and
`ℰ` finite locally free of constant rank `n`, `χ(X, f^*ℰ) = r · deg(ℰ) + n · χ(X, 𝒪_X)`, with `r`
the rank of `f_*𝒪_X` at the generic point. -/
private theorem eulerCharacteristic_pullback_eq (k : Type u) [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] (πY : Y ⟶ Spec (.of k)) [IsCurve k πY]
    [IsProper πY] [IsProper (f ≫ πY)] (E : Y.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    (hQ : SheafOfModules.IsCoherent ((Scheme.Modules.pullback f).obj E))
    (hOX : SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)) :
    eulerCharacteristic k (f ≫ πY) ((Scheme.Modules.pullback f).obj E) =
      (Scheme.Modules.fiberRank
          ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
          (genericPoint (Y : Type u)) : ℤ) *
          curveDegree k πY (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := πY))) E n +
        (n : ℤ) * eulerCharacteristic k (f ≫ πY) (SheafOfModules.unit X.ringCatSheaf) := by
  have : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian πY
  have hE : SheafOfModules.IsCoherent E :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k πY E n
  have hP : SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) :=
    DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite f _
  have : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent := inferInstance
  obtain ⟨hT, h⟩ :=
    exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add
      k πY E n
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
  rw [← eulerCharacteristic_tensorSheaf_pushforward_unit k f πY E hE hQ hP hT, h,
    eulerCharacteristic_pushforward_of_isAffineHom k f πY _ hOX hP]

/-- **[Stacks, Tag 0AYZ]** Let `f : X ⟶ Y` be a nonconstant morphism of proper curves over a field
`k`, and let `ℰ` be a finite locally free `𝒪_Y`-module of constant rank `n`. Then `deg(f^*ℰ) =
deg(X/Y) · deg(ℰ)`. -/
@[stacks 0AYZ]
theorem curveDegree_pullback_eq_degreeOver_mul (k : Type u) [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k))
    [IsCurve k πX] [IsCurve k πY] [IsProper πX] [IsProper πY]
    (f : X ⟶ Y) (hf : f ≫ πY = πX) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y)
    (E : Y.Modules) (n : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n] :
    @curveDegree k _ X πX _ (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := πX)))
        ((Scheme.Modules.pullback f).obj E) n (isFiniteLocallyFreeOfRank_pullback f E n) =
      (@degreeOver X Y f _ _ (locallyOfFiniteType_of_isCurve_comp k πX πY f hf)
          (isDominant_of_not_constant k πX πY f hnc) : ℤ) *
        curveDegree k πY (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := πY))) E n := by
  subst hf
  have : IsFinite f := isFinite_of_not_constant k (f ≫ πY) πY f rfl hnc
  have := isFiniteLocallyFreeOfRank_pullback f E n
  have hOX : SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (f ≫ πY)
  have hQ : SheafOfModules.IsCoherent ((Scheme.Modules.pullback f).obj E) :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k (f ≫ πY)
      ((Scheme.Modules.pullback f).obj E) n
  rw [curveDegree_eq_eulerCharacteristic_sub, eulerCharacteristic_pullback_eq k f πY E n hQ hOX,
    fiberRank_pushforward_unit_genericPoint_eq_degreeOver k (f ≫ πY) πY f rfl hnc]
  ring

end AlgebraicGeometry
