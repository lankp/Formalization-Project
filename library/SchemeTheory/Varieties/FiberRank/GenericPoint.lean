/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiberRank/GenericPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Length
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fibre rank at the generic point of an integral scheme

The local ring of an integral scheme at the generic point is the function field. Hence the fibre
rank there of a coherent module is the dimension of the stalk, and it is additive along short exact
sequences.

## Main results

* `AlgebraicGeometry.Scheme.Modules.free_stalk_genericPoint`: the stalk of a module at the generic
  point is free.
* `AlgebraicGeometry.Scheme.Modules.fiberRank_genericPoint_eq_finrank_stalk`: the fibre rank at the
  generic point is the dimension of the stalk over the function field.
* `AlgebraicGeometry.Scheme.Modules.fiberRank_genericPoint_add_of_shortExact`: additivity of the
  fibre rank at the generic point along short exact sequences of coherent modules.

## References

* [Stacks Project, Tag 0AYV](https://stacks.math.columbia.edu/tag/0AYV)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- The dimension of finite-dimensional vector spaces is additive along short exact sequences. -/
@[sga "6 I 6.0" "(ii), special case"]
private theorem finrank_eq_add_of_exact (K M₁ M₂ M₃ : Type u) [Field K]
    [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
    [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
    [AddCommGroup M₃] [Module K M₃] [Module.Finite K M₃]
    (f : M₁ →ₗ[K] M₂) (g : M₂ →ₗ[K] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    Module.finrank K M₂ = Module.finrank K M₁ + Module.finrank K M₃ := by
  have h := Module.length_eq_add_of_exact f g hf hg hfg
  simp only [Module.length_eq_finrank] at h
  exact_mod_cast h

/-- **The stalk of a coherent module is a finite module over the local ring at the point.**
Coherence is used only through finiteness of type; no Noetherian hypothesis and no integrality
are needed. -/
theorem finite_stalk_of_isCoherent {X : Scheme.{u}} (F : X.Modules) [hF : F.IsCoherent] (x : X) :
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) :=
  have : F.IsFiniteType := hF.isFiniteType
  _root_.SheafOfModules.finite_stalk X.sheaf F x

/-- The stalk of a module on an integral scheme at the generic point is free over the local ring
there. -/
theorem free_stalk_genericPoint {X : Scheme.{u}} [IsIntegral X] (F : X.Modules) :
    letI : Module (X.presheaf.stalk (genericPoint X)) (F.presheaf.stalk (genericPoint X)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val (genericPoint X)
    Module.Free (X.presheaf.stalk (genericPoint X)) (F.presheaf.stalk (genericPoint X)) := by
  let A := ToType (X.presheaf.stalk (genericPoint X))
  let M := ToType (F.presheaf.stalk (genericPoint X))
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (genericPoint X)
  let : Field A := inferInstanceAs (Field X.functionField)
  exact Module.Free.of_divisionRing A M

/-- The fibre rank at the generic point of a module of finite type on an integral scheme is the
dimension of its stalk there over the function field. -/
theorem fiberRank_genericPoint_eq_finrank_stalk {X : Scheme.{u}} [IsIntegral X]
    (F : X.Modules) [F.IsFiniteType] :
    letI : Module (X.presheaf.stalk (genericPoint X)) (F.presheaf.stalk (genericPoint X)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val (genericPoint X)
    fiberRank F (genericPoint X) =
      Module.finrank (X.presheaf.stalk (genericPoint X))
        (F.presheaf.stalk (genericPoint X)) :=
  fiberRank_eq_finrank_stalk F (genericPoint X) (free_stalk_genericPoint F)

open DCAG.SheafOfModules.FlatShortExact in
/-- The fibre rank at the generic point of an integral scheme is additive along short exact
sequences of coherent modules. -/
@[sga "6 I 6.0" "(ii), special case"]
theorem fiberRank_genericPoint_add_of_shortExact {X : Scheme.{u}} [IsIntegral X]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [h₁ : S.X₁.IsCoherent] [h₂ : S.X₂.IsCoherent] [h₃ : S.X₃.IsCoherent] :
    fiberRank S.X₂ (genericPoint X) =
      fiberRank S.X₁ (genericPoint X) + fiberRank S.X₃ (genericPoint X) := by
  have t₁ : S.X₁.IsFiniteType := h₁.isFiniteType
  have t₂ : S.X₂.IsFiniteType := h₂.isFiniteType
  have t₃ : S.X₃.IsFiniteType := h₃.isFiniteType
  rw [fiberRank_genericPoint_eq_finrank_stalk S.X₁,
    fiberRank_genericPoint_eq_finrank_stalk S.X₂,
    fiberRank_genericPoint_eq_finrank_stalk S.X₃]
  obtain ⟨f, g, hf, hfg, hg⟩ :=
    stalkShortExact (X := X.toRingedSpace) S hS (genericPoint X)
  let K := ToType (X.presheaf.stalk (genericPoint X))
  let : Field K := inferInstanceAs (Field X.functionField)
  let (E : X.Modules) : Module K (abStalk (X := X.toRingedSpace) E (genericPoint X)) :=
    stalkModule E (genericPoint X)
  have fin : ∀ E : X.Modules, E.IsFiniteType →
      Module.Finite K (abStalk (X := X.toRingedSpace) E (genericPoint X)) := fun E _ ↦
    _root_.SheafOfModules.finite_stalk X.sheaf E (genericPoint X)
  have := fin _ t₁
  have := fin _ t₂
  have := fin _ t₃
  exact finrank_eq_add_of_exact K (abStalk (X := X.toRingedSpace) S.X₁ (genericPoint X))
    (abStalk (X := X.toRingedSpace) S.X₂ (genericPoint X))
    (abStalk (X := X.toRingedSpace) S.X₃ (genericPoint X)) f g hf hg hfg

end AlgebraicGeometry.Scheme.Modules
