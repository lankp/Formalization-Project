/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/GenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import SchemeTheory.ChowHomologyAndChernClasses.FlatPullbackCycles.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.NormalizationDescent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap

/-!
# The generic fibre of a dominant morphism of integral schemes

Let `π : V ⟶ T` be a dominant morphism of integral schemes and let `η` be the generic point of
`T`. The generic fibre `V_η = V ×_T Spec κ(η)` is integral, the inclusion `V_η ⟶ V` is dominant,
and that inclusion is an isomorphism on every local ring and preserves codimension.

For a proper dominant morphism `π : V ⟶ T` of integral schemes with `dim_δ(V) = dim_δ(T) + 1` and
a nonzero rational function `f` on `V`, it follows that

  `∑_{x ↦ η} ord_x(f) · [κ(x) : κ(η)] = 0`,

and hence that proper pushforward of cycles respects rational equivalence.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.genericFiberPoint`: the point of the generic fibre lying under
  the generic point of the source.

## Main results

* `AlgebraicGeometry.isIso_stalkMap_of_flat_of_surjectiveOnStalks`: a flat morphism with
  surjective stalk maps is an isomorphism on local rings.
* `AlgebraicGeometry.isIso_stalkMap_fiberι_genericPoint'`,
  `AlgebraicGeometry.coheight_fiberι_genericPoint`: the inclusion of the generic fibre is an
  isomorphism on local rings and preserves codimension.
* `AlgebraicGeometry.isIntegral_fiber_genericPoint`,
  `AlgebraicGeometry.isDominant_fiberι_genericPoint`: the generic fibre of a dominant morphism
  of integral schemes is integral, and its inclusion is dominant.

## References

* [Stacks Project, Tag 02S2](https://stacks.math.columbia.edu/tag/02S2)
* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 02QO](https://stacks.math.columbia.edu/tag/02QO)
* [Stacks Project, Tag 02IZ](https://stacks.math.columbia.edu/tag/02IZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Flat morphisms that are surjective on local rings -/

/-- A flat surjective local homomorphism of local rings is bijective. -/
theorem bijective_of_flat_of_surjective {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] (hflat : φ.Flat)
    (hsurj : Function.Surjective φ) : Function.Bijective φ := by
  let _ : Algebra R S := φ.toAlgebra
  have : Module.Flat R S := hflat
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom φ›
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)
  exact ⟨FaithfulSMul.algebraMap_injective R S, hsurj⟩

/-- A flat morphism that is surjective on local rings is an isomorphism on local rings. -/
theorem isIso_stalkMap_of_flat_of_surjectiveOnStalks {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [SurjectiveOnStalks f] (x : X) : IsIso (f.stalkMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_of_flat_of_surjective (f.stalkMap x).hom (Flat.stalkMap f x)
      (SurjectiveOnStalks.stalkMap_surjective f x))

/-! ### The local rings of a generic fibre -/

variable {X Y : Scheme.{u}}

/-- For an integral scheme `Y`, the morphism to `Y` from the spectrum of the residue field at its
generic point is flat. -/
instance flat_fromSpecResidueField_genericPoint (Y : Scheme.{u}) [IsIntegral Y] :
    Flat (Y.fromSpecResidueField (genericPoint Y)) := by
  refine Flat.of_stalkMap _ fun x ↦ RingHom.Flat.of_isField ?_ _
  rw [Scheme.fromSpecResidueField_apply]
  exact Field.toIsField Y.functionField

/-- The inclusion of the fibre over the generic point of an integral scheme is flat. -/
instance flat_fiberι_genericPoint (f : X ⟶ Y) [IsIntegral Y] :
    Flat (f.fiberι (genericPoint Y)) :=
  inferInstanceAs (Flat (pullback.fst f (Y.fromSpecResidueField (genericPoint Y))))

/-- The inclusion of the generic fibre is an isomorphism on the local ring at every point of the
generic fibre. -/
theorem isIso_stalkMap_fiberι_genericPoint' (f : X ⟶ Y) [IsIntegral Y]
    (x : f.fiber (genericPoint Y)) : IsIso ((f.fiberι (genericPoint Y)).stalkMap x) :=
  isIso_stalkMap_of_flat_of_surjectiveOnStalks (f.fiberι (genericPoint Y)) x

/-! ### The generic fibre of a dominant morphism of integral schemes -/

/-- The point of the generic fibre of a dominant morphism of integral schemes that lies under the
generic point of the source. -/
def Scheme.Hom.genericFiberPoint (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    f.fiber (genericPoint Y) :=
  (f.fiberHomeo (genericPoint Y)).symm
    ⟨genericPoint X, ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)⟩

/-- The inclusion of the generic fibre maps `AlgebraicGeometry.Scheme.Hom.genericFiberPoint` to
the generic point of the source. -/
@[simp]
theorem Scheme.Hom.fiberι_genericFiberPoint (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] :
    (f.fiberι (genericPoint Y)).base f.genericFiberPoint = genericPoint X :=
  f.fiberι_fiberHomeo_symm _ _

/-- Every point of the generic fibre is a specialization of
`AlgebraicGeometry.Scheme.Hom.genericFiberPoint`. -/
theorem specializes_genericFiberPoint (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]
    (z : f.fiber (genericPoint Y)) : f.genericFiberPoint ⤳ z := by
  refine ((f.fiberι (genericPoint Y)).isEmbedding.isInducing.specializes_iff).mp ?_
  rw [Scheme.Hom.fiberι_genericFiberPoint]
  exact genericPoint_specializes _

/-- The generic fibre of a dominant morphism of integral schemes is irreducible. -/
instance irreducibleSpace_fiber_genericPoint (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] : IrreducibleSpace (f.fiber (genericPoint Y)) := by
  refine { toNonempty := ⟨f.genericFiberPoint⟩, toPreirreducibleSpace := ⟨?_⟩ }
  rintro u v hu hv ⟨a, -, hau⟩ ⟨b, -, hbv⟩
  exact ⟨f.genericFiberPoint, Set.mem_univ _,
    (specializes_genericFiberPoint f a).mem_open hu hau,
    (specializes_genericFiberPoint f b).mem_open hv hbv⟩

/-- The generic fibre of a morphism from a reduced scheme to an integral scheme is reduced. -/
instance isReduced_fiber_genericPoint (f : X ⟶ Y) [IsReduced X] [IsIntegral Y] :
    IsReduced (f.fiber (genericPoint Y)) := by
  have hst : ∀ z : f.fiber (genericPoint Y),
      _root_.IsReduced ((f.fiber (genericPoint Y)).presheaf.stalk z) := by
    intro z
    have _ := isIso_stalkMap_fiberι_genericPoint' f z
    set e := (asIso (Scheme.Hom.stalkMap (f.fiberι (genericPoint Y)) z)).commRingCatIsoToRingEquiv
    refine ⟨fun x hx ↦ ?_⟩
    have h0 := _root_.IsReduced.eq_zero (e.symm x) (hx.map e.symm.toRingHom)
    simpa using congrArg e h0
  exact @isReduced_of_isReduced_stalk _ hst

/-- The generic fibre of a dominant morphism of integral schemes is integral. -/
instance isIntegral_fiber_genericPoint (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    IsIntegral (f.fiber (genericPoint Y)) :=
  @isIntegral_of_irreducibleSpace_of_isReduced _ (isReduced_fiber_genericPoint f) inferInstance

/-- The inclusion of the generic fibre of a dominant morphism of integral schemes is dominant. -/
instance isDominant_fiberι_genericPoint (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    IsDominant (f.fiberι (genericPoint Y)) := by
  refine ⟨denseRange_iff_closure_range.mpr (Set.eq_univ_of_forall fun x ↦ ?_)⟩
  have hsub : ({genericPoint X} : Set X) ⊆ Set.range (f.fiberι (genericPoint Y)).base := by
    rintro y rfl
    exact ⟨f.genericFiberPoint, Scheme.Hom.fiberι_genericFiberPoint f⟩
  have hmono := closure_mono hsub
  rw [genericPoint_closure X] at hmono
  exact hmono (Set.mem_univ x)

end AlgebraicGeometry

end
