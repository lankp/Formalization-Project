/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/Presentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Tor via finite free presentations

For a finite free presentation `0 → K → Aᵗ → M → 0` of an `A`-module `M`, this file identifies
`Tor₁(M, -)` with the kernel of `K ⊗ - → Aᵗ ⊗ -`, naturally in the second variable, shows that
free modules are Tor-acyclic in positive degrees, and constructs the dimension-shifting
isomorphisms `Tor_{q+2}(M, N) ≅ Tor_{q+1}(K, N)` together with their naturality.
-/

open CategoryTheory

variable {A : Type*} [CommRing A]

/-- An additive functor preserving homology sends `ExactAt` to `ExactAt`. -/
theorem exactAt_mapHomologicalComplex {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] {ι : Type*} (c : ComplexShape ι) (F : C ⥤ D) [F.Additive]
    [F.PreservesHomology] (K : HomologicalComplex C c) (i : ι) (h : K.ExactAt i) :
    ((F.mapHomologicalComplex c).obj K).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff]
  rw [HomologicalComplex.exactAt_iff] at h
  have : ((F.mapHomologicalComplex c).obj K).sc i = (K.sc i).map F := rfl
  rw [this]
  exact h.map F

/-- `X ⊗ -` preserves finite colimits, since `tensorLeft X` is a left adjoint. -/
private theorem preservesFiniteColimits_tensorLeft (X : ModuleCat A) :
    Limits.PreservesFiniteColimits (MonoidalCategory.tensorLeft X) := by
  have : Limits.PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X) :=
    (ihom.adjunction X).leftAdjoint_preservesColimits
  exact Limits.PreservesColimitsOfSize.preservesFiniteColimits _

open CategoryTheory.Limits in
/-- **A flat module is Tor-acyclic in every positive degree.** If `X` is a flat `A`-module, then
`Tor_{p+1}(X, N) = 0` for every `N`; in particular this applies to `Aᵗ = Fin t → A`, which is
free hence flat. -/
@[sga "1 IV 4.3" "(iii) ⇒ (iv)"]
theorem isZero_Tor_succ_of_flat (X : ModuleCat A) [Module.Flat A X] (N : ModuleCat A) (p : ℕ) :
    IsZero (((Tor (ModuleCat A) (p + 1)).obj X).obj N) := by
  have P : ProjectiveResolution N := (HasProjectiveResolution.out (Z := N)).some
  set FT := (MonoidalCategory.tensoringLeft (ModuleCat A)).obj X with hFT
  have iAdd : FT.Additive := by rw [hFT]; infer_instance
  have hFC : Limits.PreservesFiniteColimits FT := preservesFiniteColimits_tensorLeft X
  have hFL : Limits.PreservesFiniteLimits FT := by rw [hFT]; infer_instance
  have iPH : FT.PreservesHomology := Functor.preservesHomologyOfExact FT
  have hexact : ((FT.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).ExactAt (p + 1) :=
    exactAt_mapHomologicalComplex _ FT P.complex (p + 1) (P.complex_exactAt_succ p)
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hexact
  have hz : IsZero ((HomologicalComplex.homologyFunctor (ModuleCat A) (ComplexShape.down ℕ)
          (p + 1)).obj ((FT.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex)) := hexact
  exact IsZero.of_iso hz (P.isoLeftDerivedObj FT (p + 1))

/-- The tensoring functor `(tensoringLeft (ModuleCat A)).obj X = X ⊗ -` preserves finite
colimits, since `tensorLeft X` is a left adjoint. -/
@[ega "0 4.1.5" "special case", sga "4 IV 12.9" "special case", sga "5 V 1.2.1" "Module case"]
instance (priority := 10000) tensoringLeftPreservesFiniteColimits (X : ModuleCat A) :
    Limits.PreservesFiniteColimits ((MonoidalCategory.tensoringLeft (ModuleCat A)).obj X) := by
  have : Limits.PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X) :=
    (ihom.adjunction X).leftAdjoint_preservesColimits
  exact Limits.PreservesColimitsOfSize.preservesFiniteColimits _

/-- The tensoring functor `(tensoringLeft (ModuleCat A)).obj X` preserves zero morphisms. -/
instance (priority := 10000) tensoringLeftPreservesZeroMorphisms (X : ModuleCat A) :
    ((MonoidalCategory.tensoringLeft (ModuleCat A)).obj X).PreservesZeroMorphisms :=
  inferInstanceAs ((MonoidalCategory.tensorLeft X).PreservesZeroMorphisms)
