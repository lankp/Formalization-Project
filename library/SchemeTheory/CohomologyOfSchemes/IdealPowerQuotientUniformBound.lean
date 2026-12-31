/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/FormalFunctionsFrom02O8.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.IntertwinedFiltration
public import SchemeTheory.CohomologyOfSchemes.IdealPowerQuotientCohomologyBound
public import SchemeTheory.CohomologyOfSchemes.ReesCohomologyFiniteReduction

/-!
# Uniform bounds in the theorem on formal functions

Let `X` be proper over `Spec A` with `A` Noetherian, `I` an ideal of `A` and `ℱ` coherent on `X`.
For every `p` there is a `c` with the following properties. The kernel of
`Hᵖ(X, ℱ) ⟶ Hᵖ(X, ℱ / Iⁿℱ)` lies in `I^{n-c} Hᵖ(X, ℱ)` for `n ≥ c`.  The image of `Hᵖ(X, ℱ / Iᵏℱ)`
in `Hᵖ(X, ℱ / Iⁿℱ)` is that of `Hᵖ(X, ℱ)` for `k ≥ n + c`.

They follow from the finiteness of the module `⨁ₙ Hᵖ(X, Iⁿℱ)` over the Rees algebra `⨁ₙ Iⁿ`.

## Main results

* `DCAG.Cohomology.FormalFunctions.exists_uniform_bound_cohomology_idealPowerQuotient`: this
  statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02O8, 02OA, 02OB
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped ModuleCat.Algebra

universe u

namespace DCAG.Cohomology.FormalFunctions

open DCAG.Cohomology.AffineBase DCAG.Algebraization DCAG.IntertwinedFiltration

attribute [local instance] baseSectionsAlgebra

/-! ### The cohomology as an `A`-module -/

variable (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (I : Ideal A)
  (F : X.Modules) (p : ℕ)

/-- The homomorphism `A ⟶ Γ(X, 𝒪_X)`, given by functions on opens, is that of the structure
morphism. -/
lemma baseRingToSections_op_top_eq_baseRingHom :
    (AlgebraicGeometry.baseRingToSections A (Over.mk f) (op ⊤) : A →+* Γ(X, ⊤)) =
      baseRingHom A f := by
  ext a
  change (X.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op).hom (baseRingHom A f a) =
    baseRingHom A f a
  rw [show (homOfLE (le_top (a := (⊤ : X.Opens)))).op = 𝟙 (op (⊤ : X.Opens)) from rfl,
    CategoryTheory.Functor.map_id]
  rfl

/-- The two structures of an `A`-module on `Hᵖ(X, ℱ)` agree: by functions on `X` and by restriction
of scalars. -/
def cohomologyBaseEquiv :
    cohomology (Over.mk f) F p ≃ₗ[A] cohomologyOverBase A f p F where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' a x :=
    Eq.trans
      (show a • x = (baseRingHom A f a : Γ(X, ⊤)) • x from
        congrArg (fun r : Γ(X, ⊤) ↦ r • x)
          (DFunLike.congr_fun (baseRingToSections_op_top_eq_baseRingHom A f) a))
      rfl
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity of `Hᵖ(X, ℱ)` takes `Iᵐ Hᵖ(X, ℱ)` for one structure to that for the other. -/
lemma mem_pow_smul_top_cohomologyOverBase (m : ℕ) (x : cohomology (Over.mk f) F p)
    (hx : x ∈ I ^ m • (⊤ : Submodule A (cohomology (Over.mk f) F p))) :
    cohomologyBaseEquiv A f F p x ∈
      I ^ m • (⊤ : Submodule A (cohomologyOverBase A f p F)) := by
  refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) fun y z hy hz ↦ ?_
  · rw [map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · rw [map_add]
    exact add_mem hy hz

/-! ### Images and kernels -/

/-- If the image of `Hᵖ(X, Iᵏℱ)` in `Hᵖ(X, ℱ)` lies in `I^{k-c} Hᵖ(X, ℱ)` for one structure, then it
does for the other. -/
lemma range_cohomologyOverBaseMap_le_pow_smul_top {c k : ℕ}
    (himg : LinearMap.range (cohomologyProj I (Over.mk f) F p k) ≤
      I ^ (k - c) • (⊤ : Submodule A (cohomology (Over.mk f) F p))) :
    LinearMap.range (cohomologyOverBaseMap A f p
        (idealPowerMultiple (baseIdealSheaf A I f) k F).ι).hom ≤
      I ^ (k - c) • (⊤ : Submodule A (cohomologyOverBase A f p F)) := by
  rintro y ⟨z, rfl⟩
  exact mem_pow_smul_top_cohomologyOverBase A f I F p (k - c)
    (cohomologyProj I (Over.mk f) F p k z) (himg ⟨z, rfl⟩)

/-- If the kernels of the maps from `H^q(X, Iᵏℱ)` to `H^q(X, ℱ)` and to `H^q(X, Iᵐℱ)` agree over
`A`, then they agree over `Γ(X, 𝒪_X)`. -/
lemma ker_cohomology_idealPowerMultiple_eq {q k m : ℕ} (h : m ≤ k)
    (hker : LinearMap.ker (cohomologyProj I (Over.mk f) F q k) =
      LinearMap.ker (cohomologyTr I (Over.mk f) F q h)) :
    LinearMap.ker (((moduleGlobalSections X).rightDerived q).map
        (idealPowerMultiple (baseIdealSheaf A I f) k F).ι).hom =
      LinearMap.ker (((moduleGlobalSections X).rightDerived q).map
        (submoduleInclusion (idealPowerMultiple_antitone (baseIdealSheaf A I f) F h))).hom :=
  Submodule.ext fun x ↦
    Iff.trans (LinearMap.mem_ker (f := cohomologyProj I (Over.mk f) F q k) (y := x)).symm
      (Iff.trans (SetLike.ext_iff.1 hker x)
        (LinearMap.mem_ker (f := cohomologyTr I (Over.mk f) F q h) (y := x)))

/-! ### The bounds -/

/-- Let `X` be proper over `Spec A` with `A` Noetherian, `I` an ideal and `ℱ` coherent.  There is a
`c` such that the kernel of `Hᵖ(X, ℱ) ⟶ Hᵖ(X, ℱ / Iⁿℱ)` lies in `I^{n-c} Hᵖ(X, ℱ)` for `n ≥ c`, the
system of the `Hᵖ(X, ℱ / Iⁿℱ)` satisfies the Mittag-Leffler condition, and the image of
`Hᵖ(X, ℱ / Iᵏℱ)` in `Hᵖ(X, ℱ / Iⁿℱ)` is that of `Hᵖ(X, ℱ)` for `k ≥ n + c`. -/
theorem exists_uniform_bound_cohomology_idealPowerQuotient
    (A : Type u) [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (hX : AlgebraicGeometry.IsProper f) (I : Ideal A) (F : X.Modules)
    (hF : SheafOfModules.IsCoherent F) (p : ℕ) :
    ∃ c : ℕ,
      (∀ n : ℕ, c ≤ n →
          LinearMap.ker (cohomologyOverBaseMap A f p
              (cokernel.π (C := X.Modules)
                (idealPowerMultiple (baseIdealSheaf A I f) n F).ι)).hom ≤
            I ^ (n - c) • (⊤ : Submodule A (cohomologyOverBase A f p F))) ∧
        IsMittagLefflerCategorical
          (adicQuotientSystem (baseIdealSheaf A I f) F ⋙
            (moduleGlobalSections X).rightDerived p) ∧
        ∀ n k : ℕ, (hk : n + c ≤ k) →
          LinearMap.range (((moduleGlobalSections X).rightDerived p).map
              (idealPowerQuotientDrop (baseIdealSheaf A I f)
                ((Nat.le_add_right n c).trans hk) F)).hom =
            LinearMap.range (((moduleGlobalSections X).rightDerived p).map
              (cokernel.π (C := X.Modules)
                (idealPowerMultiple (baseIdealSheaf A I f) n F).ι)).hom :=
  have : _root_.SheafOfModules.IsCoherent F := hF
  have key := fun q ↦ exists_uniform_bound_cohomology I (Over.mk f) F q
    (isCohomologyReesFinite I (Over.mk f) F q hX)
  exists_uniform_bound_cohomology_idealPowerQuotient_of_range_le A f I F p
    (fun q ↦ (key q).imp fun _ h k hk ↦
      range_cohomologyOverBaseMap_le_pow_smul_top A f I F q (h.1 k hk))
    (fun q ↦ (key q).imp fun c h k hk ↦
      ker_cohomology_idealPowerMultiple_eq A f I F (Nat.sub_le k c) (h.2 (k - c) k (by lia)))

end DCAG.Cohomology.FormalFunctions
