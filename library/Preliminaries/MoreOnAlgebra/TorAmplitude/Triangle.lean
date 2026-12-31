/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/Triangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Tor-amplitude and distinguished triangles

Let `(K, L, M)` be a distinguished triangle in `D(R)`.  Bounds on the Tor amplitude of `M` and of
one of `K` and `L` give one for the other ([stacks 0655]).

## Main definitions

* `DCAG.TorAmplitudeTriangle.DerivedTensoring`: the datum of a triangulated endofunctor
  `- ⊗_R^L M : D(R) ⥤ D(R)` for every `R`-module `M`.
* `DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn`: tor-amplitude relative to such a datum.

## Main results

* `DCAG.TorAmplitudeTriangle.hasTorAmplitudeIn_obj₂_of_obj₁_obj₃`,
  `DCAG.TorAmplitudeTriangle.hasTorAmplitudeIn_obj₁_of_obj₂_obj₃`: two of
  the implications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits

universe u v w

namespace DCAG.TorAmplitudeTriangle

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The derived category `D(R)` of `R`-modules. -/
abbrev DerivedCat := DerivedCategory (ModuleCat.{u} R)

/-- A *derived tensoring datum* over `R`: for every `R`-module `M`, a triangulated
endofunctor `derTensor M : D(R) ⥤ D(R)` representing `- ⊗_R^L M`. -/
structure DerivedTensoring where
  /-- The functor `- ⊗_R^L M : D(R) ⥤ D(R)`. -/
  derTensor : ModuleCat.{u} R → DerivedCat R ⥤ DerivedCat R
  /-- `- ⊗_R^L M` commutes with the shift. -/
  commShift : ∀ M, (derTensor M).CommShift ℤ
  /-- `- ⊗_R^L M` is a triangulated (exact) functor. -/
  isTriangulated : ∀ M, letI := commShift M; (derTensor M).IsTriangulated

attribute [instance] DerivedTensoring.commShift DerivedTensoring.isTriangulated

variable {R}

/-- Tor-amplitude. An object `K ∈ D(R)` *has tor-amplitude in `[a, b]`* (with
respect to a derived tensoring datum `D`) if for every `R`-module `M` and every
integer `i` with `i < a` or `b < i`, the cohomology `Hⁱ(K ⊗_R^L M)` vanishes. -/
def HasTorAmplitudeIn (D : DerivedTensoring R) (K : DerivedCat R) (a b : ℤ) : Prop :=
  ∀ (M : ModuleCat.{u} R) (i : ℤ), (i < a ∨ b < i) →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj ((D.derTensor M).obj K))

/-! ## The propagation implications over an uncertified datum -/

/-- In a distinguished triangle `(K, L, M)`, if `K` and `M` both have tor-amplitude in `[a, b]`,
then `L` has tor-amplitude in `[a, b]`, relative to an arbitrary derived tensoring datum. -/
theorem hasTorAmplitudeIn_obj₂_of_obj₁_obj₃
    (D : DerivedTensoring R) (T : Triangle (DerivedCat R)) (hT : T ∈ distTriang (DerivedCat R))
    (a b : ℤ)
    (hK : HasTorAmplitudeIn D T.obj₁ a b)
    (hM : HasTorAmplitudeIn D T.obj₃ a b) :
    HasTorAmplitudeIn D T.obj₂ a b := by
  intro M i hi
  have hex := DerivedCategory.HomologySequence.exact₂ ((D.derTensor M).mapTriangle.obj T)
    ((D.derTensor M).map_distinguished T hT) i
  exact hex.isZero_of_both_zeros ((hK M i hi).eq_zero_of_src _)
    ((hM M i hi).eq_zero_of_tgt _)

/-- In a distinguished triangle `(K, L, M)`, if `L` has tor-amplitude in `[a+1, b+1]` and `M`
has tor-amplitude in `[a, b]`, then `K` has tor-amplitude in `[a+1, b+1]`, relative to an
arbitrary derived tensoring datum. -/
theorem hasTorAmplitudeIn_obj₁_of_obj₂_obj₃
    (D : DerivedTensoring R) (T : Triangle (DerivedCat R)) (hT : T ∈ distTriang (DerivedCat R))
    (a b : ℤ)
    (hL : HasTorAmplitudeIn D T.obj₂ (a + 1) (b + 1))
    (hM : HasTorAmplitudeIn D T.obj₃ a b) :
    HasTorAmplitudeIn D T.obj₁ (a + 1) (b + 1) := by
  intro M i hi
  have hex := DerivedCategory.HomologySequence.exact₁ ((D.derTensor M).mapTriangle.obj T)
    ((D.derTensor M).map_distinguished T hT) (i - 1) i (by lia)
  have hi' : i - 1 < a ∨ b < i - 1 := hi.imp sub_lt_iff_lt_add.mpr lt_sub_iff_add_lt.mpr
  exact hex.isZero_of_both_zeros ((hM M (i - 1) hi').eq_zero_of_src _)
    ((hL M i hi).eq_zero_of_tgt _)

end DCAG.TorAmplitudeTriangle

namespace DCAG.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

/-! ## Invariance under isomorphism -/

/-- Tor amplitude against a derived tensoring datum only depends on the isomorphism class of the
object of the derived category. -/
lemma hasTorAmplitudeIn_of_iso {R : Type u} [CommRing R]
    (D : DCAG.TorAmplitudeTriangle.DerivedTensoring R)
    {X Y : DerivedCategory (ModuleCat.{u} R)} (e : X ≅ Y) {a b : ℤ}
    (h : DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn D X a b) :
      DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn D Y a b := by
  intro M i hi
  exact (h M i hi).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso ((D.derTensor M).mapIso e.symm))

end DCAG.TorAmplitude
