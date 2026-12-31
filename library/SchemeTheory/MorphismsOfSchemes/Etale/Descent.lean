/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Preliminaries.MoreOnAlgebra.FaithfullyFlatDescent
public import SchemeTheory.Descent.MorphismProperty.LocalFiniteness
public import SchemeTheory.MorphismsOfSchemes.Flat.Descent
import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp

/-!
# Étale descent along a surjective flat morphism

Let `f : X ⟶ Y` be a surjective étale morphism and `q : Y ⟶ S` a morphism locally of finite
presentation. If `f ≫ q` is étale, so is `q`.

## Main results

* `DCAG.Etale.formallyUnramified_stalkMap`: formal unramifiedness of the stalk maps of `q` descends
  along a surjective smooth `f`.
* `DCAG.Etale.etale_of_comp_surjective_etale_of_locallyOfFinitePresentation`: the descent of
  étaleness.

## References

* [Stacks Project, Tag 02K6](https://stacks.math.columbia.edu/tag/02K6)
-/

@[expose] public section

open CategoryTheory TensorProduct AlgebraicGeometry

universe u

namespace DCAG.Etale

variable {X Y S : Scheme.{u}}

/-- The stalk maps of a flat morphism are faithfully flat, being flat and local. -/
private theorem faithfullyFlat_stalkMap (f : X ⟶ Y) [Flat f] (x : X) :
    (f.stalkMap x).hom.FaithfullyFlat := by
  algebraize [(f.stalkMap x).hom]
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- If `f : X ⟶ Y` is surjective and smooth and `f ≫ q` is formally unramified, every stalk map of
`q : Y ⟶ S` is formally unramified. -/
theorem formallyUnramified_stalkMap (f : X ⟶ Y) (q : Y ⟶ S) [Surjective f] [Smooth f]
    [FormallyUnramified (f ≫ q)] (y : Y) :
    (q.stalkMap y).hom.FormallyUnramified := by
  obtain ⟨x, rfl⟩ := f.surjective y
  have hfs : (f.stalkMap x).hom.FormallySmooth := by
    have h := f.smoothLocus_eq_top
    rw [← Scheme.Hom.mem_smoothLocus, h]
    trivial
  have hff := faithfullyFlat_stalkMap f x
  have hcu : ((f.stalkMap x).hom.comp (q.stalkMap (f x)).hom).FormallyUnramified := by
    rw [← DCAG.ModuleSkyscraper.stalkMap_hom_comp]; exact FormallyUnramified.stalkMap (f ≫ q) x
  algebraize [(q.stalkMap (f x)).hom, (f.stalkMap x).hom,
    (f.stalkMap x).hom.comp (q.stalkMap (f x)).hom]
  have h := RingHom.formallyUnramified_algebraMap.mpr
    (RingTheory.FormallySmoothDescent.formallyUnramified_of_faithfullyFlat
      (S.presheaf.stalk (q (f x))) (Y.presheaf.stalk (f x)) (X.presheaf.stalk x))
  rwa [RingHom.algebraMap_toAlgebra] at h

/-- **Stacks 02K6.** If `f : X ⟶ Y` is surjective and étale, `f ≫ q` is étale and `q : Y ⟶ S` is
locally of finite presentation, then `q` is étale. -/
@[stacks 02K6]
theorem etale_of_comp_surjective_etale_of_locallyOfFinitePresentation (f : X ⟶ Y) (q : Y ⟶ S)
    [Surjective f] [Etale f] [Etale (f ≫ q)] [LocallyOfFinitePresentation q] :
    Etale q :=
  have : Flat q := flat_of_comp_of_surjective_flat f q
  have : FormallyUnramified q :=
    HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
      (formallyUnramified_stalkMap f q)
  Etale.of_formallyUnramified_of_flat q

end DCAG.Etale

end
