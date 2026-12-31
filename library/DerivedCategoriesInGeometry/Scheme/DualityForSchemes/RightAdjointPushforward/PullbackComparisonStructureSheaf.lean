/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/
PullbackComparisonStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparison

/-!
# The map `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)`

Let `f : X ⟶ Y` be a morphism of schemes and `a` a right adjoint of
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.  The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` at `L = 𝒪_Y`, followed by
the isomorphism `K ⊗ᴸ 𝒪_Y ≅ K`, is the map `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)` of [Stacks, Tag 0A9S].

## Main definitions

* `DCAG.Duality.compareWithPullback`: the map `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)`.
* `DCAG.Duality.twistedInverseImageCompareWithPullback`: this map for the twisted inverse image
  `f^×`.

## Main results

* `DCAG.Duality.compareWithPullback_naturality`: the map is natural in `K`.

## References

* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (α : quasiCoherentDerivedTensorSwap Y ⋙ quasiCoherentDerivedPullback' f ⟶
      (quasiCoherentDerivedPullback' f).prod (quasiCoherentDerivedPullback' f) ⋙
        quasiCoherentDerivedTensorSwap X)

section

variable [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
    IsIso (projectionFormulaMap f hpush α E K)]
  {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
  (adj : quasiCoherentDerivedPushforward f hpush ⊣ a)
  (ρ : (quasiCoherentDerivedTensor Y).flip.obj (derivedStructureSheaf Y) ≅ 𝟭 _)

/-- **The map `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)`** of [Stacks, Tag 0A9S], for a right adjoint `a` of `Rf_*`
and an isomorphism `ρ` from `K ⊗ᴸ 𝒪_Y` to `K`, natural in `K`. -/
@[stacks 0A9S]
def compareWithPullback (K : quasiCoherentDerivedCategory Y) :
    ((quasiCoherentDerivedTensor X).obj
        ((quasiCoherentDerivedPullback' f).obj K)).obj
        (a.obj (derivedStructureSheaf Y)) ⟶
      a.obj K :=
  compareWithPullbackTensor f hpush α adj K (derivedStructureSheaf Y) ≫
    a.map (ρ.hom.app K)

/-- The map `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)` is natural in `K`.  See also [Stacks, Tag 0A9S]. -/
theorem compareWithPullback_naturality {K K' : quasiCoherentDerivedCategory Y} (h : K ⟶ K') :
    ((quasiCoherentDerivedTensor X).map
          ((quasiCoherentDerivedPullback' f).map h)).app
          (a.obj (derivedStructureSheaf Y)) ≫
        compareWithPullback f hpush α adj ρ K' =
      compareWithPullback f hpush α adj ρ K ≫ a.map h := by
  have hρ : ((quasiCoherentDerivedTensor Y).map h).app (derivedStructureSheaf Y) ≫
      ρ.hom.app K' = ρ.hom.app K ≫ h := ρ.hom.naturality h
  unfold compareWithPullback
  rw [← Category.assoc, compareWithPullbackTensor_naturality_left, Category.assoc, Category.assoc,
    ← a.map_comp, ← a.map_comp, hρ]

end

section TwistedInverseImage

variable [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
    IsIso (projectionFormulaMap f hpush α E K)]
  [(quasiCoherentDerivedPushforward f hpush).IsLeftAdjoint]

/-- **The map `Lf^*K ⊗ᴸ f^×𝒪_Y ⟶ f^×K`** for the twisted inverse image `f^×`.  See also
[Stacks, Tag 0A9S]. -/
def twistedInverseImageCompareWithPullback
    (ρ : (quasiCoherentDerivedTensor Y).flip.obj (derivedStructureSheaf Y) ≅ 𝟭 _)
    (K : quasiCoherentDerivedCategory Y) :
    ((quasiCoherentDerivedTensor X).obj
        ((quasiCoherentDerivedPullback' f).obj K)).obj
        ((twistedInverseImage f hpush).obj (derivedStructureSheaf Y)) ⟶
      (twistedInverseImage f hpush).obj K :=
  compareWithPullback f hpush α (twistedInverseImageAdjunction f hpush) ρ K

end TwistedInverseImage

end DCAG.Duality

end
