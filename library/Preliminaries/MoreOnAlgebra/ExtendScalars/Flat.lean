/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/ExtendScalars/Flat.lean
StacksFrontier/Homology/ExtendScalars/IndependentUniverses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Exactness of extension of scalars

Let `f : R →+* S` be a homomorphism of commutative rings, in any universes. Extension of scalars
`ModuleCat.extendScalars f` is additive and preserves finite colimits. If `f` is flat, then it
preserves finite limits too, hence the cohomology of complexes.

## Main results

* `ModuleCat.extendScalars_preservesFiniteColimits`,
  `ModuleCat.extendScalars_preservesFiniteLimits_of_flat`.
* `ModuleCat.extendScalarsHomologyIso`: for `f` flat, `Hⁱ(S ⊗_R K) ≅ S ⊗_R Hⁱ(K)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)

/-- Extension of scalars is additive. -/
instance additive_extendScalars : (extendScalars.{u, v, w} f).Additive := by
  refine ⟨fun {_ _ a b} ↦ hom_ext ?_⟩
  let _ := f.toAlgebra
  exact LinearMap.baseChange_add (A := S) a.hom b.hom

/-- Extension of scalars preserves finite colimits. -/
theorem extendScalars_preservesFiniteColimits :
    PreservesFiniteColimits (extendScalars.{u, v, w} f) := by
  let _ := f.toAlgebra
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun T hT ↦ ⟨?_, ?_⟩
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (lTensor_exact S ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT.exact)
        hT.moduleCat_surjective_g)
  · exact (epi_iff_surjective _).2 (LinearMap.lTensor_surjective S hT.moduleCat_surjective_g)

/-- Extension of scalars along a flat ring map preserves finite limits. -/
theorem extendScalars_preservesFiniteLimits_of_flat (hf : f.Flat) :
    PreservesFiniteLimits (extendScalars.{u, v, w} f) := by
  let _ := f.toAlgebra
  have : Module.Flat R S := hf
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun T hT ↦ ⟨?_, ?_⟩
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (Module.Flat.lTensor_exact S
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT.exact))
  · exact (mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap _ hT.moduleCat_injective_f)

/-- Extension of scalars along a flat ring map commutes with the cohomology of a complex. -/
def extendScalarsHomologyIso (hf : f.Flat)
    (K : CochainComplex (ModuleCat.{w} R) ℤ) (i : ℤ) :
    (((extendScalars.{u, v, w} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i ≅
      (extendScalars.{u, v, w} f).obj (K.homology i) := by
  let F : ModuleCat.{w} R ⥤ ModuleCat.{max v w} S := extendScalars.{u, v, w} f
  letI : PreservesFiniteLimits F := extendScalars_preservesFiniteLimits_of_flat.{u, v, w} f hf
  letI : PreservesFiniteColimits F := extendScalars_preservesFiniteColimits.{u, v, w} f
  letI : F.PreservesHomology := Functor.preservesHomologyOfExact F
  exact (K.sc i).mapHomologyIso F

end

/-- Extension of scalars along `f : R →+* S` carries the `R`-module `R`, lifted to the universe of
`S`, to `S`. -/
def extendScalarsULiftIso {R : Type u} {S : Type (max u v)} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (extendScalars.{u, max u v, max u v} f).obj (of R (ULift.{max u v} R)) ≅ of S S := by
  letI : Algebra R S := f.toAlgebra
  let X := (restrictScalars f).obj (of S S)
  letI : Module S X := inferInstance
  letI : SMulCommClass R S X := sMulCommClass_mk f X
  letI : IsScalarTower R S X := ⟨fun r s x ↦ by
    change (f r * s) • x = f r • (s • x)
    exact mul_smul (f r) s x⟩
  letI : IsScalarTower R S S := IsScalarTower.of_algebraMap_eq' rfl
  let e : ULift.{max u v} R ≃ₗ[R] R := ULift.moduleEquiv
  let e' : TensorProduct R X (ULift.{max u v} R) ≃ₗ[S] TensorProduct R X R :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S X) e
  exact LinearEquiv.toModuleIso (e'.trans (TensorProduct.AlgebraTensorModule.rid R S S))

section

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat)
include hf

/-- The statement `extendScalars_preservesFiniteLimits_of_flat` for two rings in one universe `u`
and modules in `max v u`. -/
lemma extendScalars_preservesFiniteLimits_of_flat' :
    PreservesFiniteLimits (extendScalars.{u, u, max v u} f) :=
  extendScalars_preservesFiniteLimits_of_flat f hf

/-- Extension of scalars along a flat ring map preserves homology. -/
@[ega "III 6.1.1" "special case"]
lemma extendScalars_preservesHomology_of_flat :
    (extendScalars.{u, u, max v u} f).PreservesHomology := by
  have := extendScalars_preservesFiniteLimits_of_flat'.{u, v} f hf
  have := extendScalars_preservesFiniteColimits.{u, u, max v u} f
  exact Functor.preservesHomologyOfExact _

/-- Extension of scalars along a flat ring map carries acyclic complexes to acyclic complexes. -/
lemma acyclic_extendScalarsComplex_of_flat (M : CochainComplex (ModuleCat.{max v u} R) ℤ)
    (hM : M.Acyclic) :
    (((extendScalars.{u, u, max v u} f).mapHomologicalComplex (.up ℤ)).obj M).Acyclic := by
  have := extendScalars_preservesHomology_of_flat.{u, v} f hf
  exact fun i ↦ ShortComplex.Exact.map (hM i) (extendScalars.{u, u, max v u} f)

end

end ModuleCat
