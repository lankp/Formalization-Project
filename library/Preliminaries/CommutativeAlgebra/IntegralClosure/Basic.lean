/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegralClosure/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.CommutativeAlgebra.IntegralClosure.Pi
public import Preliminaries.Tags.StacksAttribute

/-!
# Finite presentation and integral closure under ring maps

## Main results

* `Module.FinitePresentation.restrictScalars_iff`: for `R → S` finite and of finite presentation, an
  `S`-module is finitely presented over `R` if and only if it is over `S`.
* `IsIntegralClosure.pi_iff`: over a finite index set, `∏ S' i` is the integral closure of `∏ R i`
  in `∏ S i` if and only if each `S' i` is the integral closure of `R i` in `S i`.

## References

* [Stacks Project, Tag 0561](https://stacks.math.columbia.edu/tag/0561)
* [Stacks Project, Tag 0564](https://stacks.math.columbia.edu/tag/0564)
* [Stacks Project, Tag 0CY9](https://stacks.math.columbia.edu/tag/0CY9)
* For `Algebra.finite_iff_isIntegral_and_finiteType`: [EGA, II 6.1.2]
* For `Module.Finite.base_change`: [SGA, 1 III 1.4], [EGA, III 2.6.2.1]
* For `RingHom.IsIntegral.tower_top`: [EGA, II 6.1.5]
* For `Algebra.IsIntegral.tensorProduct`: [EGA, II 6.1.5]
* For `Module.Finite.base_change`: [EGA, II 6.1.5]
* For `RingHom.IsIntegral.trans`: [EGA, II 6.1.5]
-/

@[expose] public section

namespace Module.FinitePresentation

open TensorProduct in
/-- If `S` is a finite `R`-algebra and an `S`-module `M` is finitely presented over `R`, then `M` is
finitely presented over `S`. This is the finite case of [Stacks, Tag 0561]. -/
private theorem of_restrictScalars_finitePresentation (R S M : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite R S] [Module.FinitePresentation R M] : Module.FinitePresentation S M := by
  -- `M` is a quotient of `S ⊗[R] M`, a finite `R`-module since `S` and `M` are, so the kernel is
  -- finitely generated already as an `R`-submodule.
  let f : S ⊗[R] M →ₗ[S] M := LinearMap.liftBaseChange S .id
  have hf : Function.Surjective f := fun m ↦ ⟨1 ⊗ₜ m, by simp [f]⟩
  exact Module.finitePresentation_of_surjective f hf
    (.of_restrictScalars R (Module.FinitePresentation.fg_ker (R := R) (f.restrictScalars R) hf))

/-- Let `R → S` be finite and of finite presentation. An `S`-module is finitely presented over `R`
if and only if it is finitely presented over `S`. -/
@[stacks 0564]
theorem restrictScalars_iff (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite R S] [Algebra.FinitePresentation R S] :
    Module.FinitePresentation R M ↔ Module.FinitePresentation S M :=
  have : Module.FinitePresentation R S := .of_finite_of_finitePresentation R S
  ⟨fun _ ↦ of_restrictScalars_finitePresentation R S M, fun _ ↦ .trans R M S⟩

end Module.FinitePresentation

/-- A family of predicates, each holding at `0`, holds at every coordinate of `Pi.single i x` if
and only if it holds at `x`. -/
private theorem forall_pi_single_iff {ι : Type*} [DecidableEq ι] {B : ι → Type*}
    [∀ i, Zero (B i)] {P : ∀ i, B i → Prop} (h0 : ∀ i, P i 0) {i : ι} (x : B i) :
    (∀ j, P j (Pi.single i x j)) ↔ P i x := by
  refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa
  · simpa [Pi.single_eq_of_ne hj] using h0 j

section Pi

variable {ι : Type*} {A B : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Semiring (B i)]
  [∀ i, Algebra (A i) (B i)]

/-- The structure map of a product algebra is injective if and only if each of its components
is. -/
private theorem injective_algebraMap_pi_iff :
    Function.Injective (algebraMap (∀ i, A i) (∀ i, B i)) ↔
      ∀ i, Function.Injective (algebraMap (A i) (B i)) := by
  have h : ⇑(algebraMap (∀ i, A i) (∀ i, B i)) = Pi.map fun i ↦ ⇑(algebraMap (A i) (B i)) := by
    ext y i
    rw [Pi.map_apply, algebraMap_pi_apply]
  rw [h, Pi.map_injective]

/-- An element of a product algebra lies in the range of the structure map if and only if each of
its components does. -/
private theorem exists_algebraMap_pi_eq_iff (x : ∀ i, B i) :
    (∃ y : ∀ i, A i, algebraMap (∀ i, A i) (∀ i, B i) y = x) ↔
      ∀ i, ∃ y : A i, algebraMap (A i) (B i) y = x i := by
  simp only [funext_iff, algebraMap_pi_apply]
  exact (Classical.skolem (p := fun i y ↦ algebraMap (A i) (B i) y = x i)).symm

/-- An element of `∏ i, B i` supported at a single index `i` lies in the range of the structure
map if and only if its `i`-th coordinate lies in the range of `algebraMap (A i) (B i)`. -/
private theorem exists_algebraMap_eq_pi_single_iff [DecidableEq ι] {i : ι} (x : B i) :
    (∃ y : ∀ j, A j, algebraMap (∀ j, A j) (∀ j, B j) y = Pi.single i x) ↔
      ∃ y : A i, algebraMap (A i) (B i) y = x := by
  rw [exists_algebraMap_pi_eq_iff]
  exact forall_pi_single_iff (P := fun j z ↦ ∃ y : A j, algebraMap (A j) (B j) y = z)
    (fun j ↦ ⟨0, map_zero _⟩) x

end Pi

/-- An element of `∏ i, S i` supported at a single index `i` is integral over `∏ i, R i` if and
only if its `i`-th coordinate is integral over `R i`. -/
private theorem isIntegral_pi_single_iff {ι : Type*} [Finite ι] [DecidableEq ι] {R S : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)] {i : ι} {x : S i} :
    IsIntegral (∀ j, R j) (Pi.single i x) ↔ IsIntegral (R i) x := by
  rw [isIntegral_pi_iff]
  exact forall_pi_single_iff (fun _ ↦ isIntegral_zero) x

/-- Let `R i → S i` be a finite family of ring maps and `S' i → S i` algebras. Then `∏ S' i` is the
integral closure of `∏ R i` in `∏ S i` if and only if each `S' i` is the integral closure of `R i`
in `S i`. -/
@[stacks 0CY9]
theorem IsIntegralClosure.pi_iff {ι : Type*} [Finite ι] {R S S' : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, CommSemiring (S' i)]
    [∀ i, Algebra (R i) (S i)] [∀ i, Algebra (S' i) (S i)] :
    IsIntegralClosure (∀ i, S' i) (∀ i, R i) (∀ i, S i) ↔
      ∀ i, IsIntegralClosure (S' i) (R i) (S i) := by
  classical
  constructor
  · -- Test the product statement on the element of `∏ j, S j` supported at the index `i`.
    refine fun H i ↦ ⟨injective_algebraMap_pi_iff.1 H.algebraMap_injective i, fun {x} ↦ ?_⟩
    exact (isIntegral_pi_single_iff (R := R)).symm.trans
      (H.isIntegral_iff.trans (exists_algebraMap_eq_pi_single_iff (A := S') x))
  · refine fun H ↦ ⟨injective_algebraMap_pi_iff.2 fun i ↦ (H i).algebraMap_injective,
      fun {x} ↦ ?_⟩
    rw [isIntegral_pi_iff, exists_algebraMap_pi_eq_iff x]
    exact forall_congr' fun i ↦ (H i).isIntegral_iff

/-- The integral closure of `∏ i, R i` in `∏ i, S i` is `∏ i, S' i` if each `S' i` is the integral
closure of `R i` in `S i`. -/
instance IsIntegralClosure.pi {ι : Type*} [Finite ι] {R S S' : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, CommSemiring (S' i)]
    [∀ i, Algebra (R i) (S i)] [∀ i, Algebra (S' i) (S i)]
    [∀ i, IsIntegralClosure (S' i) (R i) (S i)] :
    IsIntegralClosure (∀ i, S' i) (∀ i, R i) (∀ i, S i) :=
  IsIntegralClosure.pi_iff.2 inferInstance

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

add_to_stacks 00PQ "scaling by the leading coefficient makes an element integral"
  RingHom.isIntegralElem_leadingCoeff_mul
add_to_stacks 00PQ "the degenerate case, where the top coefficient vanishes"
  RingHom.isIntegralElem_zero

add_to_stacks 02JJ "finite = integral + finite type"
  Algebra.finite_iff_isIntegral_and_finiteType
add_to_ega "0 1.0.5" Algebra.finite_iff_isIntegral_and_finiteType

add_to_stacks 02JK "(1)" Algebra.IsIntegral.tensorProduct
add_to_stacks 02JK "(2)" Module.Finite.base_change

add_to_stacks 02JM "(1)" RingHom.IsIntegral.tower_top
add_to_stacks 02JM "(2)" RingHom.Finite.of_comp_finite

add_to_stacks 00GN "integrality is stable under composition" RingHom.IsIntegral.trans
