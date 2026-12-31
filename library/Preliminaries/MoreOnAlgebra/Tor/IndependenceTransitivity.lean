/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/IndependenceTransitivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.MoreOnAlgebra.BaseChange.TorIndependence.PushoutBaseChange
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.MoreOnAlgebra.Tor.VanishingResolution

/-!
# Transitivity of Tor independence

Let `R → B → A` and `R → C` be homomorphisms of commutative rings. If `B` and `C` are Tor
independent over `R`, and `A` and `B ⊗[R] C` over `B`, then `A` and `C` are Tor independent over
`R`.

## Main definitions

* `RingTheory.TorIndependence.baseChangeProjectiveResolution`: the base change of a projective
  resolution, if Tor vanishes.

## Main results

* `RingTheory.TorIndependence.torIndependent_of_torIndependent_tensorProduct`: the statement above.

## References

* [Stacks Project, Tag 0660](https://stacks.math.columbia.edu/tag/0660)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped TensorProduct ChangeOfRings

universe u

namespace RingTheory.TorIndependence

variable {R B A C : Type u} [CommRing R] [CommRing B] [CommRing A] [CommRing C]
  [Algebra R B] [Algebra B A] [Algebra R A] [IsScalarTower R B A] [Algebra R C]

/-- The base change of `M` to `B`, restricted to `R`, is the tensor product with `B` over `R`. -/
private def baseChangeRestrictScalarsLinearEquiv (M : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars.{u} (algebraMap R B)).obj
        ((baseChangeFunctor R B).obj M) ≃ₗ[R]
      (ModuleCat.of R B ⊗ M : ModuleCat.{u} R) where
  __ := AddEquiv.refl (B ⊗[R] M)
  map_smul' r x := algebraMap_smul (M := B ⊗[R] M) B r x

/-- Base change to `B`, followed by restriction to `R`, is the tensor product with `B` over `R`. -/
private def baseChangeFunctorCompRestrictScalarsIso :
    baseChangeFunctor R B ⋙ ModuleCat.restrictScalars.{u} (algebraMap R B) ≅
      (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R B) :=
  NatIso.ofComponents (fun M ↦ (baseChangeRestrictScalarsLinearEquiv M).toModuleIso)
    fun _ ↦ rfl

/-- The base change of a projective module is projective. -/
theorem projective_baseChangeFunctor_obj (M : ModuleCat.{u} R) [Projective M] :
    Projective ((baseChangeFunctor R B).obj M) :=
  ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of B (B ⊗[R] M))

/-- If `Torₙ(B, M) = 0` over `R` for `n > 0`, then the base change to `B` of a projective resolution
of `M` is a projective resolution of `B ⊗[R] M`. -/
def baseChangeProjectiveResolution {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (h : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R B)).obj M)) :
    ProjectiveResolution ((baseChangeFunctor R B).obj M) where
  complex := ((baseChangeFunctor R B).mapHomologicalComplex _).obj P.complex
  projective n := projective_baseChangeFunctor_obj (P.complex.X n)
  π := ((baseChangeFunctor R B).mapHomologicalComplex _).map P.π ≫
    (HomologicalComplex.singleMapHomologicalComplex (baseChangeFunctor R B)
      (ComplexShape.down ℕ) 0).hom.app M
  quasiIso := by
    have ht : QuasiIso ((((tensoringLeft (ModuleCat.{u} R)).obj
        (ModuleCat.of R B)).mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) :=
      quasiIso_tensor_map_projectiveResolution_of_isZero_Tor _ _ P h
    have he : QuasiIso (((baseChangeFunctor R B ⋙
        ModuleCat.restrictScalars.{u} (algebraMap R B)).mapHomologicalComplex
          (ComplexShape.down ℕ)).map P.π) :=
      (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
        ((NatIso.mapHomologicalComplex baseChangeFunctorCompRestrictScalarsIso _).app _)
        ((NatIso.mapHomologicalComplex baseChangeFunctorCompRestrictScalarsIso _).app _)
        ((NatIso.mapHomologicalComplex baseChangeFunctorCompRestrictScalarsIso
          (ComplexShape.down ℕ)).hom.naturality P.π).symm)).2 ht
    have hb : QuasiIso (((baseChangeFunctor R B).mapHomologicalComplex
        (ComplexShape.down ℕ)).map P.π) :=
      (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
        (ModuleCat.restrictScalars.{u} (algebraMap R B))).1 he
    infer_instance

/-- The isomorphism `A ⊗[B] (B ⊗[R] M) ≃ A ⊗[R] M` is natural in `M`. -/
private theorem cancelBaseChange_comp_lTensor_baseChange {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B A N).toLinearMap ∘ₗ
        (f.baseChange B).lTensor A =
      (f.baseChange A).restrictScalars B ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B A M).toLinearMap := by
  refine TensorProduct.ext' fun a x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b m => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]

/-- The restriction of `A ⊗[B] (B ⊗[R] M)` to `R` is `A ⊗[R] M`. -/
private def tensorBaseChangeRestrictScalarsLinearEquiv (M : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars.{u} (algebraMap R B)).obj
        ((tensoringLeft (ModuleCat.{u} B)).obj (ModuleCat.of B A) |>.obj
          ((baseChangeFunctor R B).obj M)) ≃ₗ[R]
      (ModuleCat.of R A ⊗ M : ModuleCat.{u} R) where
  __ := (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B A M).toAddEquiv
  map_smul' r x :=
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R B B A M).map_smul
      (algebraMap R B r) x).trans (algebraMap_smul B r _)

/-- Base change to `B`, followed by the tensor product with `A` over `B` and restriction to `R`, is
the tensor product with `A` over `R`. -/
private def baseChangeTensorRestrictScalarsIso :
    baseChangeFunctor R B ⋙ (tensoringLeft (ModuleCat.{u} B)).obj (ModuleCat.of B A) ⋙
        ModuleCat.restrictScalars.{u} (algebraMap R B) ≅
      (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R A) :=
  NatIso.ofComponents (fun M ↦ (tensorBaseChangeRestrictScalarsLinearEquiv (A := A) M).toModuleIso)
    (fun {M N} f ↦ by
      ext x
      exact LinearMap.congr_fun (cancelBaseChange_comp_lTensor_baseChange (R := R) (B := B)
        (A := A) f.hom) x)

/-- If `B` and `C` are Tor independent over `R`, and `A` and `B ⊗[R] C` over `B`, then `A` and `C`
are Tor independent over `R`. -/
theorem torIndependent_of_torIndependent_tensorProduct (h₁ : TorIndependent R B C)
    (h₂ : TorIndependent B A (B ⊗[R] C)) : TorIndependent R A C := by
  rw [torIndependent_iff_isZero_tor] at h₁ h₂ ⊢
  intro n hn
  let P := projectiveResolution (ModuleCat.of R C)
  let Q := baseChangeProjectiveResolution (B := B) P h₁
  let TB := (tensoringLeft (ModuleCat.{u} B)).obj (ModuleCat.of B A)
  let TR := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R A)
  let G := ModuleCat.restrictScalars.{u} (algebraMap R B)
  have hB : IsZero ((TB.leftDerived n).obj ((baseChangeFunctor R B).obj
      (ModuleCat.of R C))) := h₂ n hn
  have hQ : ((TB.mapHomologicalComplex _).obj Q.complex).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hB.of_iso (Q.isoLeftDerivedObj TB n).symm
  have hG : ((G.mapHomologicalComplex _).obj ((TB.mapHomologicalComplex _).obj
      Q.complex)).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff] at hQ ⊢
    exact hQ.map G
  let e : (G.mapHomologicalComplex _).obj ((TB.mapHomologicalComplex _).obj Q.complex) ≅
      (TR.mapHomologicalComplex _).obj P.complex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ (baseChangeTensorRestrictScalarsIso (A := A) (B := B)).app (P.complex.X k))
      (fun i j _ ↦ ((baseChangeTensorRestrictScalarsIso (A := A) (B := B)).hom.naturality
        (P.complex.d i j)).symm)
  have hP : ((TR.mapHomologicalComplex _).obj P.complex).ExactAt n := hG.of_iso e
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hP
  exact hP.of_iso (P.isoLeftDerivedObj TR n)

end RingTheory.TorIndependence
