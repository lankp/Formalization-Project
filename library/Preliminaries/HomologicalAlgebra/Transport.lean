/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.EdgeStep
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Transporting a spectral sequence along an exact functor

Let `F : C ⥤ D` be an additive functor between abelian categories which preserves homology (for
instance an exact functor). Applying `F` degreewise to every page of a spectral sequence of `C`
produces a spectral sequence of `D`: the identification of the homology of a page with the next
page is transported by the canonical isomorphism `ShortComplex.mapHomologyIso`, which is
available exactly because `F` preserves homology. The construction is functorial in the spectral
sequence, and the resulting functor therefore carries isomorphisms of spectral sequences to
isomorphisms.

The motivating special case is `F = AddCommGrpCat.uliftFunctor`, which changes the universe of a
spectral sequence of abelian groups without changing any of its pages, differentials or
page-to-page identifications. This is what lets a spectral sequence whose terms are Hom groups of
a category be compared with one whose terms are Hom groups of its derived category, the two
living in unrelated universes: both are lifted to their common upper bound.

Also recorded here is the converse direction of `SpectralSequence.isIso_hom_of_GE`: a morphism of
spectral sequences which is an isomorphism on the *first* page is an isomorphism, the inverse
being assembled page by page from the inverses supplied by that lemma.

## Main definitions

* `CategoryTheory.SpectralSequence.map`: the spectral sequence `F(E)` obtained by applying `F` to
  every page of `E`.

## Implementation notes

No `set_option` is used. The naturality square for `mapFunctor.map` is not accessible to `rw` in
the shape in which it arises: the first factor of the goal is
`HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) pq`, whose `HasHomology`
instance is the one of `(F.mapHomologicalComplex _).obj (E.page r)` rather than the one of the
short complex `((E.page r).sc pq).map F` that `ShortComplex.mapHomologyIso_hom_naturality` speaks
about. The two are definitionally equal but not type-correct for each other under the `implicit`
transparency level, so a bare `rw [← Functor.map_comp]` or even `rw [Category.assoc]` fails to
build its motive. A single `change` puts the goal in the short-complex spelling, after which every
remaining step is either a rewrite by a fully explicit equation (`hsplit`, `hjoin`, and the
`show … from f.comm`) or a term-mode `congrArg`/`Category.assoc`.
-/

@[expose] public noncomputable section

namespace CategoryTheory

namespace SpectralSequence

open Limits

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

section Map

variable (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **A homology-preserving additive functor transports spectral sequences.** The `r`-th page of
`E.map F` is the image of the `r`-th page of `E` under `F`, and the identification of the homology
of a page with the next page is the one of `E`, transported by the canonical isomorphism
`ShortComplex.mapHomologyIso` between the homology of an image and the image of the homology. -/
def map (E : SpectralSequence C c r₀) : SpectralSequence D c r₀ where
  page r hr := (F.mapHomologicalComplex _).obj (E.page r hr)
  iso r r' pq hrr' hr :=
    ((E.page r hr).sc pq).mapHomologyIso F ≪≫ F.mapIso (E.iso r r' pq hrr' hr)

/-- The `r`-th page of `E.map F` is the image of the `r`-th page of `E` under `F`. -/
@[simp]
lemma map_page (E : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    (E.map F).page r hr = (F.mapHomologicalComplex _).obj (E.page r hr) :=
  rfl

end Map

end SpectralSequence

end CategoryTheory

end
