/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.TruncGEOfIsLESingle

/-!
# Morphisms out of the top cohomology object

Let $E$ be an object of the derived category of an abelian category whose cohomology vanishes in
degrees greater than $n$.  A nonzero morphism $H^n(E) \to M$ gives a nonzero morphism
$E \to M[-n]$, the composition with the truncation $E \to \tau^{\geq n} E \cong H^n(E)[-n]$.

## Main results

* `DerivedCategory.exists_ne_zero_of_homology`: the nonzero morphism $E \to M[-n]$.

## Tags

derived category, truncation, cohomology
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If the cohomology of $E$ vanishes in degrees greater than $n$, then a nonzero morphism
$H^n(E) \to M$ gives a nonzero morphism from $E$ to $M$ placed in degree $n$. -/
theorem DerivedCategory.exists_ne_zero_of_homology (E : DerivedCategory C) (n : ℤ)
    [TStructure.t.IsLE E n] {M : C} (g : (homologyFunctor C n).obj E ⟶ M) (hg : g ≠ 0) :
    ∃ f : E ⟶ (singleFunctor C n).obj M, f ≠ 0 := by
  let e := truncGEIsoSingleHomologyOfIsLE E n
  refine ⟨(TStructure.t.truncGEπ n).app E ≫ e.hom ≫ (singleFunctor C n).map g, fun h ↦ hg ?_⟩
  have := DerivedCategory.isIso_homologyMap_truncGEπ_app (C := C) n n le_rfl E
  have h' : (homologyFunctor C n).map ((singleFunctor C n).map g) = 0 := by
    have h' := congrArg (homologyFunctor C n).map h
    rw [Functor.map_comp, Functor.map_comp, Functor.map_zero] at h'
    exact zero_of_epi_comp _ (zero_of_epi_comp _ h')
  have hn := (singleFunctorCompHomologyFunctorIso C n).hom.naturality g
  rw [Functor.comp_map, h', zero_comp] at hn
  exact (cancel_epi ((singleFunctorCompHomologyFunctorIso C n).hom.app _)).1
    (hn.symm.trans comp_zero.symm)
