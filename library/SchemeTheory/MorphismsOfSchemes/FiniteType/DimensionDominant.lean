/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/DimensionDominant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.SetTheory.Cardinal.ENat
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import SchemeTheory.Varieties.Defs.Fibre

/-!
# Dimension of integral schemes and dominant morphisms

Let `f : X ⟶ Y` be a dominant morphism locally of finite type of integral schemes with `Y` locally
Noetherian. Then `dim X ≤ dim Y + trdeg_{R(Y)} R(X)`, with equality if `f` is closed.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_le_add_trdeg`: the inequality.
* `AlgebraicGeometry.topologicalKrullDim_eq_add_trdeg_of_isClosedMap`: the equality for closed
  morphisms.
* `AlgebraicGeometry.Scheme.Hom.isGenericPoint_asFiber_genericPoint`: the generic point of an
  irreducible scheme is a generic point of the fibre through it.
* `AlgebraicGeometry.ringKrullDim_stalk_fiber_eq_residueFieldTrdeg`: the dimension of the local
  rings of this fibre at closed points.

## References

* [Stacks Project, Tag 02JX](https://stacks.math.columbia.edu/tag/02JX)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

attribute [local instance] specializationOrder

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The generic point of an irreducible scheme `X` is a generic point of the fibre of `f : X ⟶ Y`
through it. -/
@[sga "7 VIII 5.2" "more general"]
theorem Scheme.Hom.isGenericPoint_asFiber_genericPoint (f : X ⟶ Y) [IrreducibleSpace X] :
    IsGenericPoint (f.asFiber (genericPoint X))
      (Set.univ : Set (f.fiber (f (genericPoint X)))) := by
  refine isGenericPoint_iff_specializes.mpr fun z => iff_of_true ?_ (Set.mem_univ z)
  refine (f.fiberι (f (genericPoint X))).isEmbedding.specializes_iff.mp ?_
  rw [f.fiberι_asFiber]
  exact genericPoint_specializes _

/-- The fibre of a morphism through the generic point of an irreducible source is irreducible. -/
theorem Scheme.Hom.irreducibleSpace_fiber_genericPoint (f : X ⟶ Y) [IrreducibleSpace X] :
    IrreducibleSpace (f.fiber (f (genericPoint X))) := by
  have hirr : IsIrreducible (Set.univ : Set (f.fiber (f (genericPoint X)))) := by
    rw [← f.isGenericPoint_asFiber_genericPoint]
    exact isIrreducible_singleton.closure
  exact { toPreirreducibleSpace := ⟨hirr.2⟩
          toNonempty := ⟨f.asFiber (genericPoint X)⟩ }

/-- Let `f` be locally of finite type with irreducible source and generic point `η`. The local ring
of the fibre through `η` at a closed point has dimension `trdeg_{κ(f η)} κ(η)`. -/
@[ega "II 7.4.1" "(a) ⇔ (b), special case",
  ega "IV 13.3.4" "special case",
  ega "IV 5.5.8" "special case"]
theorem ringKrullDim_stalk_fiber_eq_residueFieldTrdeg (f : X ⟶ Y) [IrreducibleSpace X]
    [LocallyOfFiniteType f] (q : f.fiber (f (genericPoint X)))
    (hq : IsClosed ({q} : Set (f.fiber (f (genericPoint X))))) :
    ringKrullDim ((f.fiber (f (genericPoint X))).presheaf.stalk q) =
      (residueFieldTranscendenceDegree f (genericPoint X) : WithBot ℕ∞) := by
  have _ : IrreducibleSpace (f.fiber (f (genericPoint X))) :=
    f.irreducibleSpace_fiber_genericPoint
  rw [← topologicalKrullDimAt_eq_krullDimOfRing_stalk (Y.residueField (f (genericPoint X)))
      (f.fiber (f (genericPoint X))) (f.fiberToSpecResidueField (f (genericPoint X))) q hq,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible
      (Y.residueField (f (genericPoint X))) (f.fiber (f (genericPoint X)))
      (f.fiberToSpecResidueField (f (genericPoint X))) q,
    topologicalKrullDim_eq_trdeg_residueField (Y.residueField (f (genericPoint X)))
      (f.fiber (f (genericPoint X))) (f.fiberToSpecResidueField (f (genericPoint X)))
      (f.asFiber (genericPoint X)) f.isGenericPoint_asFiber_genericPoint,
    f.trdeg_residueField_fiber (genericPoint X)]
  rfl

/-- For a dominant morphism of integral schemes, the transcendence degree of the function fields is
that of the residue fields at the generic points. -/
private theorem toENat_trdeg_functionField_eq_residueFieldTrdeg (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    letI := (functionFieldMap f).toAlgebra
    Cardinal.toENat (Algebra.trdeg Y.functionField X.functionField) =
      residueFieldTranscendenceDegree f (genericPoint X) := by
  let _ : Algebra Y.functionField X.functionField := (functionFieldMap f).toAlgebra
  let _ : Algebra (Y.residueField (f (genericPoint X))) (X.residueField (genericPoint X)) :=
    (f.residueFieldMap (genericPoint X)).hom.toAlgebra
  exact congrArg Cardinal.toENat (Algebra.trdeg_eq_of_ringEquiv
    (genericResidueEquivOfDominant f) (genericResidueEquiv X) fun a =>
      (DFunLike.congr_fun (residueFieldMap_comp_genericResidueEquivOfDominant f) a).symm)

/-- On an irreducible scheme, the supremum over the generic points of the transcendence degrees of
the residue fields is the one at the generic point. -/
private theorem iSup_residueFieldTrdeg_genericPoints (f : X ⟶ Y) [IrreducibleSpace X] :
    (⨆ ξ : genericPoints X, residueFieldTranscendenceDegree f ξ.1) =
      residueFieldTranscendenceDegree f (genericPoint X) := by
  have hsingle : genericPoints X = {genericPoint X} := genericPoints_eq_singleton
  have hmem : genericPoint X ∈ genericPoints X := by simp [hsingle]
  refine le_antisymm (iSup_le ?_) (le_iSup_of_le ⟨genericPoint X, hmem⟩ le_rfl)
  rintro ⟨ξ, hξ⟩
  obtain rfl : ξ = genericPoint X := by simpa [hsingle] using hξ
  exact le_rfl

/-- **Stacks 02JX, the inequality.** Let `f : X ⟶ Y` be a dominant morphism locally of finite type
of integral schemes with `Y` locally Noetherian. Then `dim X ≤ dim Y + trdeg_{R(Y)} R(X)`. -/
@[stacks 02JX "dimension inequality"]
theorem topologicalKrullDim_le_add_trdeg (f : X ⟶ Y) [IsLocallyNoetherian Y]
    [IsIntegral X] [IsIntegral Y] [IsDominant f] [LocallyOfFiniteType f] :
    letI := (functionFieldMap f).toAlgebra
    topologicalKrullDim X ≤ topologicalKrullDim Y +
      (Cardinal.toENat (Algebra.trdeg Y.functionField X.functionField) : WithBot ℕ∞) := by
  let _ : Algebra Y.functionField X.functionField := (functionFieldMap f).toAlgebra
  rw [toENat_trdeg_functionField_eq_residueFieldTrdeg f,
    ← iSup_residueFieldTrdeg_genericPoints f]
  exact topologicalKrullDim_le_add_iSup_residueFieldTrdeg f

/-- The coheight of a point of a scheme is the coheight of its closure among the irreducible closed
subsets. -/
private theorem coheight_closureSingleton (x : X) :
    Order.coheight (IrreducibleCloseds.closureSingleton x) = Order.coheight x := by
  have h : IrreducibleCloseds.closureSingleton x = irreducibleSetEquivPoints.symm x :=
    IrreducibleCloseds.ext (by
      rw [IrreducibleCloseds.coe_closureSingleton, coe_irreducibleEquivPoints_symm_apply])
  rw [h]
  exact Order.coheight_orderIso irreducibleSetEquivPoints.symm x

/-- The height and the coheight of an irreducible closed subset add up to at most the dimension. -/
private theorem height_add_coheight_le_topologicalKrullDim {T : Type*} [TopologicalSpace T]
    (Q : IrreducibleCloseds T) :
    (Order.height Q : WithBot ℕ∞) + (Order.coheight Q : WithBot ℕ∞) ≤ topologicalKrullDim T := by
  have : Nonempty (IrreducibleCloseds T) := ⟨Q⟩
  change _ ≤ Order.krullDim (IrreducibleCloseds T)
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_mono
    (le_iSup (fun Z : IrreducibleCloseds T => Order.height Z + Order.coheight Z) Q)

/-- Let `f : X ⟶ Y` be a closed dominant morphism locally of finite type of integral schemes and `η`
the generic point of `X`. Then `dim Y + trdeg_{κ(f η)} κ(η) ≤ dim X`. -/
@[ega "IV 5.6.8" "partial, special case", sga "3 VIB 1.5" "partial"]
private theorem add_residueFieldTrdeg_le_topologicalKrullDim (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] [LocallyOfFiniteType f] (hf : IsClosedMap f) :
    topologicalKrullDim Y + (residueFieldTranscendenceDegree f (genericPoint X) : WithBot ℕ∞) ≤
      topologicalKrullDim X := by
  set η := genericPoint X
  set F := f.fiber (f η)
  have _ : IrreducibleSpace F := f.irreducibleSpace_fiber_genericPoint
  -- A closed point of the fibre over the generic point of `Y`: the fibre is Jacobson.
  obtain ⟨q, hq⟩ : ∃ q : F, IsClosed ({q} : Set F) := by
    obtain ⟨q, hq⟩ := nonempty_inter_closedPoints (X := F) (Z := (Set.univ : Set F))
      ⟨f.asFiber η, Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
    exact ⟨q, hq.2⟩
  set x₀ : X := f.fiberι (f η) q
  set Q := IrreducibleCloseds.closureSingleton x₀ with hQdef
  -- The local ring of `X` at `x₀` surjects onto that of the fibre at `q`, whose dimension is
  -- the transcendence degree.
  have hco : (residueFieldTranscendenceDegree f η : WithBot ℕ∞) ≤
      (Order.coheight Q : WithBot ℕ∞) := by
    rw [← ringKrullDim_stalk_fiber_eq_residueFieldTrdeg f q hq, hQdef,
      coheight_closureSingleton, ← ringKrullDim_stalk_eq_coheight]
    exact ringKrullDim_le_of_surjective _ ((f.fiberι (f η)).stalkMap_surjective q)
  -- Chains in `Y` lift to chains of specializations of `x₀`, as `f` is closed.
  have hx₀ : f x₀ = genericPoint Y := by
    have hmem : x₀ ∈ f ⁻¹' {f η} := by
      rw [← Scheme.Hom.range_fiberι f (f η)]
      exact ⟨q, rfl⟩
    exact hmem.trans (map_genericPoint_of_isDominant f)
  have hheight : topologicalKrullDim Y ≤ (Order.height Q : WithBot ℕ∞) :=
    Topology.topologicalKrullDim_le_height_closureSingleton_of_specializingMap
      (fun z : X => f z) f.continuous hf.specializingMap
      (Set.top_eq_univ (α := Y) ▸ genericPoint_spec Y) hx₀
  exact (add_le_add hheight hco).trans (height_add_coheight_le_topologicalKrullDim Q)

/-- **Stacks 02JX, the equality.** Let `f : X ⟶ Y` be a closed dominant morphism locally of finite
type of integral schemes with `Y` locally Noetherian. Then `dim X = dim Y + trdeg_{R(Y)} R(X)`. -/
@[stacks 02JX "equality for closed morphisms"]
theorem topologicalKrullDim_eq_add_trdeg_of_isClosedMap (f : X ⟶ Y) [IsLocallyNoetherian Y]
    [IsIntegral X] [IsIntegral Y] [IsDominant f] [LocallyOfFiniteType f] (hf : IsClosedMap f) :
    letI := (functionFieldMap f).toAlgebra
    topologicalKrullDim X = topologicalKrullDim Y +
      (Cardinal.toENat (Algebra.trdeg Y.functionField X.functionField) : WithBot ℕ∞) := by
  let _ : Algebra Y.functionField X.functionField := (functionFieldMap f).toAlgebra
  refine le_antisymm (topologicalKrullDim_le_add_trdeg f) ?_
  rw [toENat_trdeg_functionField_eq_residueFieldTrdeg f]
  exact add_residueFieldTrdeg_le_topologicalKrullDim f hf

end AlgebraicGeometry

end
