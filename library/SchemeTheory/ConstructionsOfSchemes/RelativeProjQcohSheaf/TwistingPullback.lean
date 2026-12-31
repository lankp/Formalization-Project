/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/TwistingPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackCompMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCoherenceUnique
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerMapSuccessor
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerPullbackMultiplication
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Basic

/-!
# The pullback of the graded map of a quadruple

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  Let `g : T' ⟶ T` be
a morphism.  The pullback along `g` of the graded map `ψ : f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}` is a family of
morphisms from `(g ≫ f)^*𝒜_{id}` to `(g^*L)^{⊗ i}`.  It is multiplicative, and surjective where `ψ`
is.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.laurentMul`: the multiplication of the tensor
  powers.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.compComparison`: the isomorphism
  `(g ≫ f)^*M ⟶ g^*f^*M`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullback`: the isomorphism
  `g^*(L^{⊗ i}) ⟶ (g^*L)^{⊗ i}`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp`: the components of the
  pullback of `ψ`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp_mul`: the pullback is
  multiplicative.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.epi_pullbackApp`: it is surjective where
  `ψ` is.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-- The multiplication `L^{⊗ i} ⊗ L^{⊗ j} ⟶ L^{⊗ (i + j)}` of the tensor powers. -/
def laurentMul {T : Scheme.{u}} (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] (i j : ℤ) :
    (laurent L).piece i ⊗ (laurent L).piece j ⟶ (laurent L).piece (i + j) :=
  (coherentMulIso T.toRingedSpace.presheaf (isSheafStruct T) L i j).hom

/-- The multiplication of the Laurent algebra is `laurentMul`. -/
theorem laurent_mulSheaf_eq {T : Scheme.{u}}
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] (i j : ℤ) :
    (laurent L).mulSheaf i j = laurentMul L i j :=
  tensor_hom_ext fun U x y ↦
    (SheafOfModules.GradedAlgebra.mulSheaf_unit (laurent L) i j U x y).trans
      (mulBilinear_app T.toRingedSpace.presheaf (isSheafStruct T) L i j U x y)

/-- The comparison of the pullback of a tensor product is natural in both variables. -/
theorem pullbackTensorComparison_naturality_tensorHom {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)
    {A A' B B' : SheafOfModules.{u} (structureRingSheaf Y)} (u : A ⟶ A') (v : B ⟶ B') :
    (pullbackFunctor h).map (u ⊗ₘ v) ≫ pullbackTensorComparison h A' B' =
      pullbackTensorComparison h A B ≫
        ((pullbackFunctor h).map u ⊗ₘ (pullbackFunctor h).map v) := by
  rw [tensorHom_def, CategoryTheory.Functor.map_comp, Category.assoc,
    pullbackTensorComparison_naturality_right, ← Category.assoc,
    pullbackTensorComparison_naturality_left, Category.assoc, ← tensorHom_def]

variable {T' T S : Scheme.{u}}

/-- The isomorphism `(g ≫ f)^*M ⟶ g^*f^*M`. -/
def compComparison (g : T' ⟶ T) (f : T ⟶ S)
    (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    (pullbackFunctor (ringedSpaceHom (g ≫ f))).obj M ⟶
      (pullbackFunctor (ringedSpaceHom g)).obj
        ((pullbackFunctor (ringedSpaceHom f)).obj M) :=
  DCAG.PullbackCompMonoidal.comparison (ringedSpaceHom f) (ringedSpaceHom g) M

/-- The morphism `(g ≫ f)^*M ⟶ g^*f^*M` is an isomorphism. -/
instance isIso_compComparison (g : T' ⟶ T) (f : T ⟶ S)
    (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    IsIso (compComparison g f M) :=
  DCAG.PullbackCompMonoidal.isIso_comparison (ringedSpaceHom f) (ringedSpaceHom g) M

/-- The morphism `(g ≫ f)^*M ⟶ g^*f^*M` is natural in `M`. -/
theorem compComparison_naturality (g : T' ⟶ T) (f : T ⟶ S)
    {M N : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)} (φ : M ⟶ N) :
    compComparison g f M ≫ (pullbackFunctor (ringedSpaceHom g)).map
          ((pullbackFunctor (ringedSpaceHom f)).map φ) =
      (pullbackFunctor (ringedSpaceHom (g ≫ f))).map φ ≫ compComparison g f N :=
  DCAG.PullbackCompMonoidal.comparison_naturality (ringedSpaceHom f) (ringedSpaceHom g) φ

/-- The morphism `(g ≫ f)^*M ⟶ g^*f^*M` is compatible with the comparison of the pullback of a
tensor product. -/
theorem compComparison_tensor (g : T' ⟶ T) (f : T ⟶ S)
    (M N : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    compComparison g f (M ⊗ N) ≫
        (pullbackFunctor (ringedSpaceHom g)).map
            (pullbackTensorComparison (ringedSpaceHom f) M N) ≫
          pullbackTensorComparison (ringedSpaceHom g)
            ((pullbackFunctor (ringedSpaceHom f)).obj M)
            ((pullbackFunctor (ringedSpaceHom f)).obj N) =
      pullbackTensorComparison (ringedSpaceHom (g ≫ f)) M N ≫
        (compComparison g f M ⊗ₘ compComparison g f N) :=
  DCAG.PullbackCompMonoidal.comparison_tensor (ringedSpaceHom f) (ringedSpaceHom g) M N

/-- The form of `compComparison_tensor` for the inverses of the comparisons. -/
theorem inv_pullbackTensorComparison_comp_compComparison (g : T' ⟶ T) (f : T ⟶ S)
    (M N : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    inv (pullbackTensorComparison (ringedSpaceHom (g ≫ f)) M N) ≫ compComparison g f (M ⊗ N) =
      (compComparison g f M ⊗ₘ compComparison g f N) ≫
        inv (pullbackTensorComparison (ringedSpaceHom g)
            ((pullbackFunctor (ringedSpaceHom f)).obj M)
            ((pullbackFunctor (ringedSpaceHom f)).obj N)) ≫
          (pullbackFunctor (ringedSpaceHom g)).map
            (inv (pullbackTensorComparison (ringedSpaceHom f) M N)) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← Category.assoc,
    ← compComparison_tensor g f M N]
  simp

/-- The form of `inv_pullbackTensorComparison_comp_compComparison` for a morphism `m` from the
tensor product and morphisms `a` and `l` from the pullbacks of its target. -/
theorem inv_pullbackTensorComparison_comp_map_comp_compComparison (g : T' ⟶ T) (f : T ⟶ S)
    {M N K : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)} (m : M ⊗ N ⟶ K)
    {P : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    (a : (pullbackFunctor (ringedSpaceHom f)).obj K ⟶ P)
    {Q : SheafOfModules.{u} (structureRingSheaf T'.toRingedSpace)}
    (l : (pullbackFunctor (ringedSpaceHom g)).obj P ⟶ Q) :
    inv (pullbackTensorComparison (ringedSpaceHom (g ≫ f)) M N) ≫
        (pullbackFunctor (ringedSpaceHom (g ≫ f))).map m ≫
          compComparison g f K ≫ (pullbackFunctor (ringedSpaceHom g)).map a ≫ l =
      ((compComparison g f M ⊗ₘ compComparison g f N) ≫
          inv (pullbackTensorComparison (ringedSpaceHom g)
            ((pullbackFunctor (ringedSpaceHom f)).obj M)
            ((pullbackFunctor (ringedSpaceHom f)).obj N))) ≫
        (pullbackFunctor (ringedSpaceHom g)).map
          (inv (pullbackTensorComparison (ringedSpaceHom f) M N) ≫
            (pullbackFunctor (ringedSpaceHom f)).map m ≫ a) ≫ l := by
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  slice_lhs 2 3 => rw [← compComparison_naturality g f m]
  slice_lhs 1 2 => rw [inv_pullbackTensorComparison_comp_compComparison g f M N]
  simp only [Category.assoc]

/-- The morphism `g^*(L^{⊗ i}) ⟶ (g^*L)^{⊗ i}`. -/
def laurentPullback (g : T' ⟶ T) (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom g)).obj ((laurent L).piece i) ⟶
      (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece i :=
  (DCAG.TensorPowerPullback.pullbackIntPowIso (ringedSpaceHom g) L i).hom

/-- The morphism `g^*(L^{⊗ i}) ⟶ (g^*L)^{⊗ i}` is an isomorphism. -/
instance isIso_laurentPullback (g : T' ⟶ T)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] (i : ℤ) :
    IsIso (laurentPullback g L i) :=
  ⟨(DCAG.TensorPowerPullback.pullbackIntPowIso (ringedSpaceHom g) L i).inv,
    (DCAG.TensorPowerPullback.pullbackIntPowIso (ringedSpaceHom g) L i).hom_inv_id,
    (DCAG.TensorPowerPullback.pullbackIntPowIso (ringedSpaceHom g) L i).inv_hom_id⟩

/-- The morphisms `g^*(L^{⊗ i}) ⟶ (g^*L)^{⊗ i}` are multiplicative. -/
theorem laurentPullback_mul (g : T' ⟶ T)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] (i j : ℤ) :
    pullbackTensorComparison (ringedSpaceHom g) ((laurent L).piece i) ((laurent L).piece j) ≫
        (laurentPullback g L i ⊗ₘ laurentPullback g L j) ≫
          laurentMul ((pullbackFunctor (ringedSpaceHom g)).obj L) i j =
      (pullbackFunctor (ringedSpaceHom g)).map (laurentMul L i j) ≫
        laurentPullback g L (i + j) :=
  have hmap : (tensorSheafMapIso T'.toRingedSpace.presheaf (isSheafStruct T')
        (DCAG.TensorPowerPullback.pullbackIntPowIso (ringedSpaceHom g) L i)
        (DCAG.TensorPowerPullback.pullbackIntPowIso (ringedSpaceHom g) L j)).hom =
      (laurentPullback g L i ⊗ₘ laurentPullback g L j) :=
    DCAG.SheafOfModules.tensorSheafMapIso_hom_eq _ _ _ _
  ((DCAG.TensorPowerPullback.pullbackIntPowIso_coherentMulIso (ringedSpaceHom g) L i j).trans
    (congrArg (fun φ ↦ pullbackTensorComparison (ringedSpaceHom g) ((laurent L).piece i)
        ((laurent L).piece j) ≫ φ ≫
          laurentMul ((pullbackFunctor (ringedSpaceHom g)).obj L) i j) hmap)).symm

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The component of degree `i` of the pullback of `ψ` along `g : T' ⟶ T`. -/
def pullbackApp (ψ : Twisting f A d L) (g : T' ⟶ T) (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom (g ≫ f))).obj (A.piece (i * d)) ⟶
      (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece i :=
  compComparison g f (A.piece (i * d)) ≫
    (pullbackFunctor (ringedSpaceHom g)).map (ψ.app i) ≫ laurentPullback g L i

/-- The pullback of `ψ` along `g` is multiplicative. -/
theorem pullbackApp_mul (ψ : Twisting f A d L) (g : T' ⟶ T) (i j : ℤ) :
    (ψ.pullbackApp g i ⊗ₘ ψ.pullbackApp g j) ≫
        (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom (g ≫ f)) (A.piece (i * d))
            (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom (g ≫ f))).map
            (A.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
          ψ.pullbackApp g (i + j) := by
  have happ := ψ.app_mul i j
  rw [laurent_mulSheaf_eq, IsIso.eq_inv_comp] at happ
  rw [laurent_mulSheaf_eq, IsIso.eq_inv_comp]
  simp only [pullbackApp, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  slice_lhs 1 2 => rw [← compComparison_tensor g f (A.piece (i * d)) (A.piece (j * d))]
  slice_lhs 3 4 =>
    rw [← pullbackTensorComparison_naturality_tensorHom (ringedSpaceHom g) (ψ.app i) (ψ.app j)]
  slice_lhs 4 6 => rw [laurentPullback_mul g L i j]
  slice_lhs 2 4 =>
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, happ,
      CategoryTheory.Functor.map_comp]
  slice_lhs 1 2 =>
    rw [compComparison_naturality g f (M := A.piece (i * d) ⊗ A.piece (j * d))
      (N := A.piece ((i + j) * d)) (A.mulSheaf (i * d) (j * d) ≫
        eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d)))]
  simp only [Category.assoc]

/-- If `ψ` is surjective in degree `i`, so is its pullback. -/
theorem epi_pullbackApp (ψ : Twisting f A d L) (g : T' ⟶ T) (i : ℤ) (hi : Epi (ψ.app i)) :
    Epi (ψ.pullbackApp g i) := by
  have : (pullbackFunctor (ringedSpaceHom g)).IsLeftAdjoint :=
    (pullbackAdjunction (ringedSpaceHom g)).isLeftAdjoint
  have : (pullbackFunctor (ringedSpaceHom g)).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_isLeftAdjoint _
  rw [pullbackApp]
  infer_instance

end Twisting

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
