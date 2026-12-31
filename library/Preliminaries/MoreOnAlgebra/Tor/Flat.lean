/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/Presentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor of a flat module

The modules `Torₚ(X, N)` vanish for `X` flat and `p > 0`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

variable {A : Type*} [CommRing A]

/-- An additive functor that preserves homology preserves exactness of a complex in a degree. -/
theorem exactAt_mapHomologicalComplex {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] {ι : Type*} (c : ComplexShape ι) (F : C ⥤ D) [F.Additive]
    [F.PreservesHomology] (K : HomologicalComplex C c) (i : ι) (h : K.ExactAt i) :
    ((F.mapHomologicalComplex c).obj K).ExactAt i :=
  ShortComplex.Exact.map h F

/-- For a flat module `X`, the modules `Torₚ₊₁(X, N)` vanish. -/
@[sga "1 IV 4.3" "(iii) ⇒ (iv)"]
theorem isZero_Tor_succ_of_flat (X : ModuleCat A) [Module.Flat A X] (N : ModuleCat A) (p : ℕ) :
    IsZero (((Tor (ModuleCat A) (p + 1)).obj X).obj N) := by
  let P : ProjectiveResolution N := (HasProjectiveResolution.out (Z := N)).some
  let F := (MonoidalCategory.tensoringLeft (ModuleCat A)).obj X
  have : PreservesFiniteColimits F :=
    inferInstanceAs (PreservesFiniteColimits (MonoidalCategory.tensorLeft X))
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  exact .of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (exactAt_mapHomologicalComplex _ F P.complex (p + 1) (P.complex_exactAt_succ p)))
    (P.isoLeftDerivedObj F (p + 1))
