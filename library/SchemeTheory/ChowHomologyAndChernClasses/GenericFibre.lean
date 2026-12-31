/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/GenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes

/-!
# The generic fibre of a dominant morphism of integral schemes

Let `π : V ⟶ T` be a dominant morphism of integral schemes and `η` the generic point of `T`. The
generic fibre is integral, its inclusion into `V` is flat and dominant, and it is an isomorphism on
local rings.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.genericFiberPoint`: the point of the generic fibre of a dominant
  morphism of integral schemes that lies under the generic point of the source.

## Main results

* `AlgebraicGeometry.isIso_stalkMap_fiberι_genericPoint'`: the inclusion of the generic fibre is an
  isomorphism on the local ring at every point of the generic fibre.
* `AlgebraicGeometry.specializes_genericFiberPoint`: every point of the generic fibre is a
  specialization of `AlgebraicGeometry.Scheme.Hom.genericFiberPoint`.
* `AlgebraicGeometry.isIntegral_fiber_genericPoint`: the generic fibre of a dominant morphism of
  integral schemes is integral.
* `AlgebraicGeometry.isDominant_fiberι_genericPoint`: the inclusion of the generic fibre of a
  dominant morphism of integral schemes is dominant.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace

universe u

namespace AlgebraicGeometry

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

/-- The point of the generic fibre of a dominant morphism of integral schemes that lies under the
generic point of the source. -/
def Scheme.Hom.genericFiberPoint (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    f.fiber (genericPoint Y) :=
  (f.fiberHomeo (genericPoint Y)).symm
    ⟨genericPoint X, ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)⟩

/-- The inclusion of the generic fibre maps `AlgebraicGeometry.Scheme.Hom.genericFiberPoint` to the
generic point of the source. -/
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
