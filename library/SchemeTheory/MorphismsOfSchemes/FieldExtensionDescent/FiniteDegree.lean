/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FieldExtensionDescent/FiniteDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descent of ampleness and of quasi-projectivity along a finite base change

Let `k` be a field and `X` a scheme over `k`. For a nonzero finite `k`-algebra `A`, the projection
`Spec A ×_{Spec k} X → X` is finite locally free of positive rank `Module.finrank k A`, so an ample
invertible sheaf on `Spec A ×_{Spec k} X` gives one on `X` ([Stacks, Tag 0BD4]). For a finite field
extension `K/k` this is the descent of ampleness ([Stacks, Tag 0BDC]) and of quasi-projectivity
([Stacks, Tag 0BDE]) from `X_K` to `X`.

## Main results

* `Module.IsFiniteLocallyFreeOfRank.of_basis'`: a module with a basis indexed by `Fin n` is
  finite locally free of rank `n`, with the module in a universe unrelated to that of the ring.

## References

* [Stacks Project, Tag 0BDC](https://stacks.math.columbia.edu/tag/0BDC)
* [Stacks Project, Tag 0BDE](https://stacks.math.columbia.edu/tag/0BDE)
* [Stacks Project, Tag 0BD4](https://stacks.math.columbia.edu/tag/0BD4)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 00FV](https://stacks.math.columbia.edu/tag/00FV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- A module with a basis indexed by `Fin n` is finite locally free of rank `n`, for a module in a
universe unrelated to that of the ring. -/
public theorem Module.IsFiniteLocallyFreeOfRank.of_basis' {R : Type u} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Module.IsFiniteLocallyFreeOfRank R M n := by
  classical
  refine ⟨PUnit.{u + 1}, fun _ => 1, by simp, fun _ => ?_⟩
  let : Algebra R (Localization.Away (1 : R)) :=
    @OreLocalization.instAlgebra R _ (Submonoid.powers (1 : R)) _ R _ (Algebra.id R)
  have : IsLocalization (Submonoid.powers (1 : R)) (Localization.Away (1 : R)) :=
    Localization.isLocalization (R := R) (M := Submonoid.powers 1)
  exact ⟨b.ofIsLocalizedModule (Localization.Away (1 : R)) (Submonoid.powers (1 : R))
    (LocalizedModule.mkLinearMap (Submonoid.powers (1 : R)) M)⟩

end
