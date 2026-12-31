/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# The image of a spectral sequence under an exact functor

## Main definitions

* `CategoryTheory.SpectralSequence.map`: the spectral sequence obtained from `E` by applying an
  additive functor that preserves homology to every page.
-/

@[expose] public noncomputable section

namespace CategoryTheory

namespace SpectralSequence

open Limits

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

section Map

variable (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- The spectral sequence obtained from `E` by applying an additive functor `F` that preserves
homology to every page. -/
def map (E : SpectralSequence C c r₀) : SpectralSequence D c r₀ where
  page r hr := (F.mapHomologicalComplex _).obj (E.page r hr)
  iso r r' pq hrr' hr :=
    ((E.page r hr).sc pq).mapHomologyIso F ≪≫ F.mapIso (E.iso r r' pq hrr' hr)

/-- The `r`-th page of `E.map F` is the image of the `r`-th page of `E`. -/
@[simp]
lemma map_page (E : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    (E.map F).page r hr = (F.mapHomologicalComplex _).obj (E.page r hr) :=
  rfl

end Map

end SpectralSequence

end CategoryTheory
